import FiveVisits
/-! A concrete binary interface for the supplied decomposition.
Vertices have distinct bit-string names in the order of the adjacency matrix.
All length/structure markers are explicit. -/
namespace Path103.Five.Binary
open Geometry Finset
abbrev Bits := List Bool
abbrev Reader (α : Type) := Bits → Option (α × Bits)
variable {n : ℕ} {α : Type}

def putNat (n : ℕ) : Bits := List.replicate n true ++ [false]
def getNat : Reader ℕ
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => (getNat xs).map fun p => (p.1+1,p.2)

theorem nat_ok (k : ℕ) (s : Bits) : getNat (putNat k ++ s) = some (k,s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change getNat (true :: (putNat k ++ s)) = _
    rw [getNat,ih]
    rfl

def putName : Bits → Bits
  | [] => [false]
  | b :: l => true :: b :: putName l
def getName : Reader Bits
  | false :: s => some ([],s)
  | true :: b :: l => (getName l).map fun p => (b :: p.1,p.2)
  | _ => none
theorem name_ok (w s : Bits) : getName (putName w ++ s) = some (w,s) := by
  induction w with
  | nil => rfl
  | cons b l ih =>
    change getName (true :: b :: (putName l ++ s)) = _
    rw [getName,ih]
    rfl

def putVec (f : α → Bits) : (n : ℕ) → (Fin n → α) → Bits
  | 0, _ => []
  | k+1, v => f (v 0) ++ putVec f k (fun i => v i.succ)

def getVec (g : Reader α) : (n : ℕ) → Reader (Fin n → α)
  | 0 => fun s => some (Fin.elim0,s)
  | k+1 => fun s => do
    let (x,s') ← g s
    let (v,s'') ← getVec g k s'
    return (Fin.cons x v,s'')

theorem vec_ok (f : α → Bits) (g : Reader α)
    (hg : ∀ x s, g (f x ++ s) = some (x,s))
    (n : ℕ) (v : Fin n → α) (s : Bits) : getVec g n (putVec f n v ++ s) = some (v,s) := by
  induction n with
  | zero => simp [getVec,putVec,Subsingleton.elim (α := Fin 0 → α) Fin.elim0 v]
  | succ k ih =>
    have he : (Fin.cons (v 0) (fun i : Fin k => v i.succ) : Fin (k+1) → α) = v := by
      funext i
      cases i using Fin.cases <;> simp
    simp [putVec,getVec,hg,ih,he]

def index (names : Fin n → Bits) (x : Bits) :=
  (List.finRange n).find? fun i => decide (names i = x)

theorem index_ok {names : Fin n → Bits} (h : Function.Injective names) (i : Fin n) :
    index names (names i) = some i := by
  unfold index
  cases he : (List.finRange n).find? (fun j => decide (names j = names i)) with
  | none => exact ((List.find?_eq_none.mp he) i (List.mem_finRange _) (by simp)).elim
  | some j =>
    have hji := List.find?_some he
    exact congrArg some (h (of_decide_eq_true hji))


def tag : Op → Bits
  | .U => [false,true]
  | .J => [true,false]
  | .A => [true,true]

def putTree (names : Fin n → Bits) : Expr (Fin n) → Bits
  | .leaf i => false :: false :: putName (names i)
  | .node o l r => tag o ++ (putTree names l ++ putTree names r)

def getTree (names : Fin n → Bits) : ℕ → Reader (Expr (Fin n))
  | 0 => fun _ => none
  | k+1 => fun s =>
    match s with
    | false :: false :: xs => do
      let (x,ys) ← getName xs
      let i ← index names x
      return (.leaf i,ys)
    | b :: c :: xs => do
      let (l,ys) ← getTree names k xs
      let (r,zs) ← getTree names k ys
      return (.node (if b then if c then .A else .J else .U) l r,zs)
    | _ => none

theorem tree_ok {names : Fin n → Bits} (h : Function.Injective names)
    (d : Expr (Fin n)) (s : Bits) {k : ℕ} (hk : leaves d ≤ k) :
    getTree names k (putTree names d ++ s) = some (d,s) := by
  induction d generalizing k s with
  | leaf i =>
    cases k with
    | zero => exact (Nat.not_le_of_lt (positive _) hk).elim
    | succ k => simp [putTree,getTree,name_ok,index_ok h]
  | node o l r hl hr =>
    cases k with
    | zero => exact (Nat.not_le_of_lt (positive _) hk).elim
    | succ k =>
      rw [leaves] at hk
      have lpos := positive l
      have rpos := positive r
      have il := hl (putTree names r ++ s) (k := k) (by omega)
      have ir := hr s (k := k) (by omega)
      cases o <;> simp [putTree,tag,getTree,il,ir]

def getBit : Reader Bool
  | [] => none
  | b :: s => some (b,s)
def putBit (b : Bool) : Bits := [b]
abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool
def putMatrix (A : Matrix n) := putVec (putVec putBit n) n A
def getMatrix (n : ℕ) : Reader (Matrix n) := getVec (getVec getBit n) n

theorem matrix_ok (A : Matrix n) (s : Bits) : getMatrix n (putMatrix A ++ s) = some (A,s) :=
  vec_ok _ _ (vec_ok _ _ (fun _ _ => rfl) _) _ _ _

def encode (names : Fin n → Bits) (A : Matrix n) (d : Expr (Fin n)) :=
  putNat n ++ (putVec putName n names ++ (putMatrix A ++ putTree names d))

theorem n_le_bits (names : Fin n → Bits) (A : Matrix n) (d : Expr (Fin n)) :
    n ≤ (encode names A d).length := by
  simp [encode,putNat]


def matrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix n :=
  fun i j => decide (G.Adj i j)
def graph (A : Matrix n) := SimpleGraph.fromRel fun i j => A i j = true
instance graphDec (A : Matrix n) : DecidableRel (graph A).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (A i j = true ∨ A j i = true)))

theorem graph_ok (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graph (matrix G) = G := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  simp only [graph,SimpleGraph.fromRel_adj,matrix,decide_eq_true_eq]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,fun h => ⟨h.ne,.inl h⟩⟩

def execute (A : Matrix n) (d : Expr (Fin n)) :=
  if matrix (graph A) = A then solve (graph A) d else none

theorem execute_ok (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj] (d : Expr (Fin n)) :
    execute (matrix G) d = solve G d := by
  have aux (H : SimpleGraph (Fin n)) [ih : DecidableRel H.Adj] (e : H = G) :
      (if matrix H = matrix G then solve H d else none) = solve G d := by
    subst H
    have he : ih = inst := Subsingleton.elim _ _
    subst ih
    exact if_pos rfl
  exact aux _ (graph_ok G)

def decode (s : Bits) : Option (Finset Outer.Record) := do
  let (m,s₁) ← getNat s
  let (names,s₂) ← getVec getName m s₁
  if ∀ i j, names i = names j → i = j then
    let (A,s₃) ← getMatrix m s₂
    let (d,s₄) ← getTree names m s₃
    if s₄ = [] ∧ encode names A d = s then execute A d else none
  else none

theorem decode_ok {names : Fin n → Bits} (hin : Function.Injective names)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Expr (Fin n)) (hl : leaves d ≤ n) :
    decode (encode names (matrix G) d) = solve G d := by
  have ht := tree_ok hin d [] hl
  rw [List.append_nil] at ht
  simp [decode,encode,nat_ok,vec_ok putName getName name_ok,hin.eq_iff,matrix_ok,ht,execute_ok]


theorem binary_contract {names : Fin n → Bits} (hin : Function.Injective names)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d : Expr (Fin n)} (h : Supplied G d) :
    n ≤ (encode names (matrix G) d).length ∧
    decode (encode names (matrix G) d) = some (output d) ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ output d ↔ k ≤ n ∧ u ≤ n ∧ s ≤ u ∧
      c = unorderedCount G k u s) ∧
    visits d ≤ 8*((encode names (matrix G) d).length+1)^35 := by
  have hc := indexed_contract h
  rw [Fintype.card_fin] at hc
  have hB := n_le_bits names (matrix G) d
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  have hn := (Outer.order_eq hl ha).trans (Fintype.card_fin n)
  exact ⟨hB,(decode_ok hin G d hn.le).trans hc.1,hc.2.1,
    hc.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hB) _))⟩


def Canonical (s : Bits) (R : Finset Outer.Record) : Prop :=
  ∃ (m : ℕ) (names : Fin m → Bits) (G : SimpleGraph (Fin m))
    (_ : DecidableRel G.Adj) (d : Expr (Fin m)),
      Function.Injective names ∧ Supplied G d ∧ s = encode names (matrix G) d ∧ R = output d

theorem success_iff (s : Bits) (R : Finset Outer.Record) :
    decode s = some R ↔ Canonical s R := by
  constructor
  · intro h
    simp only [decode,bind,Option.bind] at h
    split at h
    · contradiction
    · rename_i z _
      obtain ⟨m,s₁⟩ := z
      dsimp only at h
      split at h
      · contradiction
      · rename_i z _
        obtain ⟨names,s₂⟩ := z
        dsimp only at h
        split at h
        · rename_i hin
          split at h
          · contradiction
          · rename_i z _
            obtain ⟨A,s₃⟩ := z
            dsimp only at h
            split at h
            · contradiction
            · rename_i z _
              obtain ⟨d,s₄⟩ := z
              dsimp only at h
              split at h
              · rename_i he
                unfold execute at h
                split at h
                · rename_i ha
                  unfold solve at h
                  split at h
                  · rename_i hv
                    refine ⟨m,names,graph A,graphDec A,d,fun _ _ => hin _ _,
                      check_exact.mp hv,?_,(Option.some.inj h).symm⟩
                    rw [ha]
                    exact he.2.symm
                  · contradiction
                · contradiction
              · contradiction
        · contradiction
  · rintro ⟨m,names,G,inst,d,hin,h,rfl,rfl⟩
    exact (binary_contract hin h).2.1
end Path103.Five.Binary

