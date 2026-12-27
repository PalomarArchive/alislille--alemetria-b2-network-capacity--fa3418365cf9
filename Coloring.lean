module
public import Channel

@[expose] public section
/-! Theorem 1. Construct the colorings of §§4.3–4.5. The proofs work for
    every first encoder even without the constant-vs-injective split. -/
namespace B2

theorem small_three {s : Finset Pair} {x y z : Pair}
    (h : s.card ≤ 2) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hxy : x = y
  · exact .inl hxy
  by_cases hxz : x = z
  · exact .inr (.inl hxz)
  by_cases hyz : y = z
  · exact .inr (.inr hyz)
  have hs : ({x,y,z} : Finset Pair) ⊆ s := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hc := (Finset.card_le_card hs).trans h
  simp [Finset.card_insert_of_notMem, hxy, hxz, hyz] at hc

theorem small_half {e : Enc} {p x y : Triple} {a b : Bit}
    (hs : (H e.2 p).card ≤ 2) (hx : x ∈ B p) (hy : y ∈ B p) :
    ¬ Adj e (a,x) (b,y) := by
  have hx' : e.2 x ∈ H e.2 p := Finset.mem_image_of_mem e.2 hx
  have hy' : e.2 y ∈ H e.2 p := Finset.mem_image_of_mem e.2 hy
  rcases small_three hs hx' hy' (center_image e.2 p) with h | h | h
  · apply touch
    rw [← h]
    exact center_image ..
  · intro he
    apply touch _ (adj_symm he)
    rw [h]
    exact Finset.mem_image_of_mem e.2 (sym_B hy)
  · apply touch
    rw [h]
    exact Finset.mem_image_of_mem e.2 (sym_B hx)

def halfColor (p : Triple) (u : X) : Bit := if u.2 ∈ B p then false else true

theorem balanced_color (e : Enc) (p : Triple)
    (hs : (H e.2 p).card ≤ 2) (ht : (H e.2 (anti p)).card ≤ 2) :
    Proper e (halfColor p) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  by_cases hx : x ∈ B p <;> by_cases hy : y ∈ B p
  · exact (small_half hs hx hy he).elim
  · simp [halfColor,hx,hy]
  · simp [halfColor,hx,hy]
  · exact (small_half ht ((opposite ..).mpr hx) ((opposite ..).mpr hy) he).elim

/-- The image of the other half is a singleton. Each noncentral leaf
    of this half sees it through one of its two neighbors across the cut. -/
theorem leaf_touch {e : Enc} {p x y : Triple} {a b : Bit}
    (ht : (H e.2 (anti p)).card = 1) (hx : x ∈ B p) (hne : x ≠ p)
    (hy : y ∉ B p) : ¬ Adj e (a,x) (b,y) := by
  have hcount := (lemma2c hx hne).2.2
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (B x ∩ B (anti p)).card by omega)
  obtain ⟨hzx,hzq⟩ := Finset.mem_inter.mp hz
  have hy' : e.2 y ∈ H e.2 (anti p) :=
    Finset.mem_image_of_mem e.2 ((opposite ..).mpr hy)
  have hz' : e.2 z ∈ H e.2 (anti p) := Finset.mem_image_of_mem e.2 hzq
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ht
  rw [hv, Finset.mem_singleton] at hy' hz'
  apply touch
  rw [hy', ← hz']
  exact Finset.mem_image_of_mem e.2 hzx

def asymmetricColor (p : Triple) (u : X) : Bit :=
  if u.2 = p then false else if u.2 ∈ B p then u.1 else true

theorem asymmetric_color (e : Enc) (p : Triple)
    (ht : (H e.2 (anti p)).card = 1) : Proper e (asymmetricColor p) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he hc
  by_cases hx : x ∈ B p <;> by_cases hy : y ∈ B p
  · by_cases xp : x = p
    · subst x
      exact touch (Finset.mem_image_of_mem e.2 hy) he
    by_cases yp : y = p
    · subst y
      exact touch (Finset.mem_image_of_mem e.2 hx) (adj_symm he)
    have hab : a = b := by simpa [asymmetricColor,hx,hy,xp,yp] using hc
    subst b
    exact Finset.disjoint_left.mp ((same_iff ..).mp he)
      (Finset.mem_image_of_mem e.2 (sym_B hx)) (Finset.mem_image_of_mem e.2 (sym_B hy))
  · by_cases xp : x = p
    · have yp : y ≠ p := by intro h; subst y; exact hy (center p)
      simp [asymmetricColor,xp,yp,hy] at hc
    exact leaf_touch ht hx xp hy he
  · by_cases yp : y = p
    · have xp : x ≠ p := by intro h; subst x; exact hx (center p)
      simp [asymmetricColor,yp,xp,hx] at hc
    exact leaf_touch ht hy yp hx (adj_symm he)
  · exact small_half (show (H e.2 (anti p)).card ≤ 2 by omega)
      ((opposite ..).mpr hx) ((opposite ..).mpr hy) he

theorem first_color (e : Enc) (h : ¬ ∃ p q, Disjoint (H e.2 p) (H e.2 q)) :
    Proper e Prod.fst := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he (hab : a = b)
  subst b
  exact h ⟨x,y,(same_iff ..).mp he⟩

theorem theorem1 (e : Enc) : Bipartite e := by
  by_cases hc : e.1 false = e.1 true
  · exact ⟨_, constant_color e hc⟩
  by_cases hf : ∃ p q, Disjoint (H e.2 p) (H e.2 q)
  · obtain ⟨p,q,h⟩ := hf
    have hpq := image_disjoint h
    subst q
    obtain ⟨hp,hq,hs⟩ := image_count h
    by_cases h₁ : (H e.2 p).card ≤ 2
    · by_cases h₂ : (H e.2 (anti p)).card ≤ 2
      · exact ⟨_, balanced_color e p h₁ h₂⟩
      · refine ⟨_, asymmetric_color e (anti p) ?_⟩
        rw [anti_anti]
        omega
    · exact ⟨_, asymmetric_color e p (by omega)⟩
  · exact ⟨_, first_color e hf⟩

end B2
