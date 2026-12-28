"""A state is a property of a selected subset.  No nondeterministic closing."""
from itertools import product
from functools import lru_cache

OPS = ('U', 'J', 'A')  # false twin, true twin, attachment retaining the left
LIVE = 'ESPDF'
ACCEPT = 'SPF'
PORT = 'SP'


def merge(op, left, right):
    """E empty, S exposed singleton, P exposed larger path, D two arms,
    F all other nonempty paths, X irreparable."""
    if op not in OPS or left not in LIVE+'X' or right not in LIVE+'X':
        raise ValueError((op, left, right))
    if left == 'X' or right == 'X':
        return 'X'
    if right == 'E':
        return left
    if left == 'E':
        if op != 'A':
            return right
        return 'F' if right in ACCEPT else 'X'
    if op == 'U':
        return 'D' if left in PORT and right in PORT else 'X'
    if (left, right) in (('D', 'S'), ('S', 'D')):
        return 'F'
    if left in PORT and right in PORT:
        return 'P' if op == 'A' and left == 'S' else 'F'
    return 'X'


def run(tree, chosen):
    if isinstance(tree, int):
        return 'S' if tree in chosen else 'E'
    op, left, right = tree
    return merge(op, run(left, chosen), run(right, chosen))


@lru_cache(None)
def allowed(op):
    return tuple((i, j, LIVE.index(merge(op, x, y)))
                 for (i, x), (j, y) in product(enumerate(LIVE), repeat=2)
                 if merge(op, x, y) != 'X')
