module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Binary two-level network: the source sends 1 + 3 bits to two memoryless
relays with 1 + 2 protected output bits. Up to one first-layer bit can change
each round; the position is not required to be the same across rounds.
A schedule is fixed before transmission; the outer code need not factor.
Adj means distinguishable (disjoint possible outputs), not confusable. -/
@[expose] public section
namespace B2
abbrev Bit := Bool
abbrev Triple := Bit × Bit × Bit
abbrev Pair := Bit × Bit
abbrev X := Bit × Triple
abbrev Y := Bit × Pair
abbrev Enc := (Bit → Bit) × (Triple → Pair)

def delta (a b : Bit) : ℕ := if a = b then 0 else 1
def d3 (x y : Triple) : ℕ :=
  delta x.1 y.1 + delta x.2.1 y.2.1 + delta x.2.2 y.2.2
def d4 (u v : X) : ℕ := delta u.1 v.1 + d3 u.2 v.2

def transmit (e : Enc) (v : X) : Y := (e.1 v.1, e.2 v.2)
def Out (e : Enc) (u : X) : Set Y :=
  {t | ∃ v, d4 u v ≤ 1 ∧ transmit e v = t}
def Adj (e : Enc) (u v : X) : Prop := @Disjoint (Set Y)
  (@CompleteSemilatticeInf.toPartialOrder (Set Y)
    (@CompleteLattice.toCompleteSemilatticeInf (Set Y)
      (@CompleteBooleanAlgebra.toCompleteLattice (Set Y)
        (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set Y)
          (@Set.instCompleteAtomicBooleanAlgebra Y)))))
  (@HeytingAlgebra.toOrderBot (Set Y)
    (@Order.Frame.toHeytingAlgebra (Set Y)
      (@CompleteDistribLattice.toFrame (Set Y)
        (@CompleteBooleanAlgebra.toCompleteDistribLattice (Set Y)
          (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set Y)
            (@Set.instCompleteAtomicBooleanAlgebra Y))))))
  (Out e u) (Out e v)
def Proper {K : Type} (e : Enc) (c : X → K) : Prop :=
  ∀ u v, Adj e u v → c u ≠ c v
def Bipartite (e : Enc) : Prop := ∃ c : X → Bit, Proper e c

theorem theorem1 (e : Enc) : Bipartite e := by sorry

abbrev Block (n : ℕ) := Fin n → X
abbrev Output (n : ℕ) := Fin n → Y
abbrev Schedule (n : ℕ) := Fin n → Enc
abbrev Code (n : ℕ) := Finset (Block n)

variable {n : ℕ}
def Multi (S : Schedule n) (u : Block n) : Set (Output n) :=
  {t | ∃ v : Block n, (∀ j, d4 (u j) (v j) ≤ 1) ∧ (∀ j, transmit (S j) (v j) = t j)}

def ZeroError (S : Schedule n) (C : Code n) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → @Disjoint (Set (Output n))
    (@CompleteSemilatticeInf.toPartialOrder (Set (Output n))
      (@CompleteLattice.toCompleteSemilatticeInf (Set (Output n))
        (@CompleteBooleanAlgebra.toCompleteLattice (Set (Output n))
          (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set (Output n))
            (@Set.instCompleteAtomicBooleanAlgebra (Output n))))))
    (@HeytingAlgebra.toOrderBot (Set (Output n))
      (@Order.Frame.toHeytingAlgebra (Set (Output n))
        (@CompleteDistribLattice.toFrame (Set (Output n))
          (@CompleteBooleanAlgebra.toCompleteDistribLattice (Set (Output n))
            (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set (Output n))
              (@Set.instCompleteAtomicBooleanAlgebra (Output n)))))))
    (Multi S u) (Multi S v)

def fixed (n : ℕ) (e : Enc) : Schedule n := fun _ => e
def attainable (n : ℕ) : Set ℕ :=
  {m | ∃ (S : Schedule n) (C : Code n), ZeroError S C ∧ C.card = m}
def stationary (n : ℕ) : Set ℕ :=
  {m | ∃ (e : Enc) (C : Code n), ZeroError (fixed n e) C ∧ C.card = m}

noncomputable def M (n : ℕ) : ℕ := sSup (attainable n)
noncomputable def Mfixed (n : ℕ) : ℕ := sSup (stationary n)

theorem exact_multishot (n : ℕ) :
    (∀ (S : Schedule n) (C : Code n), ZeroError S C → C.card ≤ 2^n) ∧
    (∃ (e : Enc) (C : Code n), ZeroError (fun _ => e) C ∧ C.card = 2^n) := by sorry

theorem paper (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest (attainable n) (2^n) ∧
    IsGreatest (stationary n) (2^n) ∧
    M n = 2^n ∧ Mfixed n = 2^n ∧
    Real.logb 2 (M n : ℝ) / (n : ℝ) = 1 ∧
    Real.logb 2 (Mfixed n : ℝ) / (n : ℝ) = 1 := by sorry

end B2
