module
public import Coloring

@[expose] public section

/-! §§2–3. A formula for the set of all observation blocks, not a
    probability model. No factorization of the outer code is assumed. -/
namespace B2

abbrev Block (n : ℕ) := Fin n → X
abbrev Output (n : ℕ) := Fin n → Y
abbrev Schedule (n : ℕ) := Fin n → Enc
abbrev Code (n : ℕ) := Finset (Block n)

variable {n : ℕ}
def Multi (S : Schedule n) (u : Block n) : Set (Output n) :=
  {t | ∃ v : Block n, (∀ j, d4 (u j) (v j) ≤ 1) ∧ (∀ j, transmit (S j) (v j) = t j)}

def ZeroError (S : Schedule n) (C : Code n) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Disjoint (Multi S u) (Multi S v)

theorem formula2 (S : Schedule n) (u : Block n) (t : Output n) :
    t ∈ Multi S u ↔ ∀ j, t j ∈ Out (S j) (u j) := by
  constructor
  · rintro ⟨v,hv,ht⟩ j
    exact ⟨v j, hv j, ht j⟩
  · intro h
    change ∀ j, ∃ v, d4 (u j) v ≤ 1 ∧ transmit (S j) v = t j at h
    choose v hv ht using h
    exact ⟨v,hv,ht⟩

theorem multi_live (S : Schedule n) (u : Block n) :
    (fun j => transmit (S j) (u j)) ∈ Multi S u :=
  (formula2 ..).mpr fun _ => live ..

theorem formula5 (S : Schedule n) (u v : Block n) (t : Output n) :
    t ∈ Multi S u ∩ Multi S v ↔ ∀ j, t j ∈ Out (S j) (u j) ∩ Out (S j) (v j) := by
  simp only [Set.mem_inter_iff, formula2, forall_and]

theorem product_edge (S : Schedule n) (u v : Block n) :
    Disjoint (Multi S u) (Multi S v) ↔ ∃ j, Adj (S j) (u j) (v j) := by
  classical
  constructor
  · intro h
    by_contra hn
    have he : ∀ j, ∃ y, y ∈ Out (S j) (u j) ∧ y ∈ Out (S j) (v j) := by
      intro j
      by_contra hy
      exact hn ⟨j, Set.disjoint_left.mpr fun y hu hv => hy ⟨y,hu,hv⟩⟩
    choose t ht using he
    obtain ⟨hu,hv⟩ := (formula5 S u v t).mpr ht
    exact Set.disjoint_left.mp h hu hv
  · rintro ⟨j,hj⟩
    exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hj
      ((formula2 ..).mp hu j) ((formula2 ..).mp hv j)

/-- The general profile argument, valid even for channels unrelated to B₂. -/
theorem profile_bound {I A : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] (C : Finset (I → A))
    (R : I → A → A → Prop) (c : (i : I) → A → K i)
    (hcol : ∀ i x y, R i x y → c i x ≠ c i y)
    (hsep : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∃ j, R j (u j) (v j)) :
    C.card ≤ ∏ j, Fintype.card (K j) := by
  let profile : ↥C → ((i : I) → K i) := fun u i => c i (u.val i)
  have hinj : Function.Injective profile := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    obtain ⟨j,hj⟩ := hsep u.val u.property v.val v.property hne
    exact hcol j _ _ hj (congrFun huv j)
  simpa only [Fintype.card_coe, Fintype.card_pi] using
    Fintype.card_le_of_injective profile hinj

theorem lemma1 (S : Schedule n) (C : Code n) (h : ZeroError S C)
    (k : Fin n → ℕ) (hc : ∀ j, ∃ c : X → Fin (k j), Proper (S j) c) :
    C.card ≤ ∏ j, k j := by
  choose c hcol using hc
  have h' := profile_bound C (fun j => Adj (S j)) c hcol
    (fun u hu v hv hne => (product_edge ..).mp (h u hu v hv hne))
  simpa only [Fintype.card_fin] using h'

theorem upper (S : Schedule n) (C : Code n) (h : ZeroError S C) :
    C.card ≤ 2^n := by
  have charts : ∀ j, ∃ c : X → Bit, Proper (S j) c := fun j => theorem1 (S j)
  choose c hcol using charts
  have h' := profile_bound (K := fun _ => Bit) C (fun j => Adj (S j)) c hcol
    (fun u hu v hv hne => (product_edge ..).mp (h u hu v hv hne))
  simpa [Bit] using h'

end B2
