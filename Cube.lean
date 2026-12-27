module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! §2 and lemma 2. Local facts about the 8-vertex cube use only
    finite reduction in Lean. There is no enumeration of network codes. -/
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
def anti (x : Triple) : Triple := (!x.1, !x.2.1, !x.2.2)
def B (x : Triple) : Finset Triple := Finset.univ.filter (fun z => d3 x z ≤ 1)
def H (g : Triple → Pair) (x : Triple) : Finset Pair := (B x).image g

theorem enc_card : Fintype.card Enc = 262144 := by
  simp [Enc, Pair, Triple, Bit, Fintype.card_prod]

theorem mem_B (x y : Triple) : y ∈ B x ↔ d3 x y ≤ 1 := by simp [B]
theorem center (x : Triple) : x ∈ B x := by simp [mem_B, d3, delta]
theorem center_image (g : Triple → Pair) (x : Triple) : g x ∈ H g x :=
  Finset.mem_image_of_mem g (center x)
theorem sym_B {x y : Triple} (h : y ∈ B x) : x ∈ B y := by
  simpa only [mem_B, d3, delta, eq_comm] using h
theorem d3_zero : ∀ x y, d3 x y = 0 ↔ x = y := by decide
theorem anti_anti : ∀ x, anti (anti x) = x := by decide

set_option maxHeartbeats 1500000 in
theorem cube_inter : ∀ x y, (¬ ∃ z, d3 x z ≤ 1 ∧ d3 y z ≤ 1) ↔ y = anti x := by
  decide

theorem lemma2a (x y : Triple) : Disjoint (B x) (B y) ↔ y = anti x := by
  simpa only [Finset.disjoint_left, mem_B, not_exists, not_and] using cube_inter x y

theorem halves : ∀ p x, (d3 (anti p) x ≤ 1 ↔ ¬d3 p x ≤ 1) := by decide

theorem opposite (p x : Triple) : x ∈ B (anti p) ↔ x ∉ B p := by
  simpa only [mem_B] using halves p x

theorem ball_size : ∀ p, (B p).card = 4 := by decide

theorem lemma2b (p : Triple) :
    Disjoint (B p) (B (anti p)) ∧ B p ∪ B (anti p) = Finset.univ ∧
    (B p).card = 4 ∧ (B (anti p)).card = 4 := by
  refine ⟨(lemma2a ..).mpr rfl, ?_, ball_size p, ball_size _⟩
  ext x
  simp only [Finset.mem_union, opposite, Finset.mem_univ, iff_true]
  exact em _

set_option maxHeartbeats 2000000 in
theorem leaf_count : ∀ p x, d3 p x ≤ 1 → x ≠ p →
    (B x ∩ B (anti p)).card = 2 := by decide

theorem lemma2c {p x : Triple} (hx : x ∈ B p) (hne : x ≠ p) :
    p ∈ B x ∧ x ∈ B x ∧ (B x ∩ B (anti p)).card = 2 :=
  ⟨sym_B hx, center x, leaf_count _ _ ((mem_B ..).mp hx) hne⟩

theorem image_disjoint {g : Triple → Pair} {x y : Triple}
    (h : Disjoint (H g x) (H g y)) : y = anti x := by
  apply (lemma2a ..).mp
  exact Finset.disjoint_left.mpr fun _ hz hw => Finset.disjoint_left.mp h
    (Finset.mem_image_of_mem g hz) (Finset.mem_image_of_mem g hw)

theorem image_count {g : Triple → Pair} {p q : Triple}
    (h : Disjoint (H g p) (H g q)) :
    1 ≤ (H g p).card ∧ 1 ≤ (H g q).card ∧ (H g p).card + (H g q).card ≤ 4 := by
  refine ⟨Finset.card_pos.mpr ⟨_, center_image g p⟩, Finset.card_pos.mpr ⟨_, center_image g q⟩, ?_⟩
  rw [← Finset.card_union_of_disjoint h]
  simpa [Pair, Bit, Fintype.card_prod] using (H g p ∪ H g q).card_le_univ

end B2
