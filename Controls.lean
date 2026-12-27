module
public import Repetition

@[expose] public section

/-! §3 and quantifier controls: a graph with clique number two need
    not be bipartite; an arbitrary relay pair need not attain the maximum. -/
namespace B2

def edge5 (x y : Fin 5) : Prop :=
  (x.val+1)%5 = y.val ∨ (y.val+1)%5 = x.val

theorem cycle5_edge : edge5 0 1 := by left; rfl

theorem cycle5_no_triangle : ∀ x y z, edge5 x y → edge5 y z → ¬edge5 z x := by
  unfold edge5
  decide

theorem cycle5_not_two_colorable :
    ¬ ∃ c : Fin 5 → Bit, ∀ i j, edge5 i j → c i ≠ c j := by
  rintro ⟨c,h⟩
  have bad : ∀ a b d e f : Bit, a ≠ b → b ≠ d → d ≠ e → e ≠ f → f ≠ a → False := by
    decide
  exact bad _ _ _ _ _ (h 0 1 (by left; rfl)) (h 1 2 (by left; rfl))
    (h 2 3 (by left; rfl)) (h 3 4 (by left; rfl)) (h 4 0 (by left; rfl))

def silent : Enc := (fun _ => false, fun _ => (false,false))

theorem constant_at_most_one (n : ℕ) (C : Code n) (h : ZeroError (fixed n silent) C) :
    C.card ≤ 1 := by
  by_contra! hc
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp hc
  have hd := h u hu v hv hne
  exact Set.disjoint_left.mp hd (multi_live _ u) (multi_live _ v)

end B2
