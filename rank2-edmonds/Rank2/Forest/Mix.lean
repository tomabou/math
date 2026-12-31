import Rank2.Forest.Trigger

/-! Only five possible linear combinations are required for a third-table
probe. Three block inputs and the nonzero transfer each rule out at most
one value. The nonzero transfer is tested over the function field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer Pencil

variable {m d : ℕ} {K J H : Type} [Field K] {grid : Fin d → K}

omit [Field K] in
theorem avoid_four (hg : Function.Injective grid) (hd : 5 ≤ d) (a b c e : K) :
    ∃ i : Fin d, grid i ≠ a ∧ grid i ≠ b ∧ grid i ≠ c ∧ grid i ≠ e := by
  classical
  have h : ({a,b,c,e} : Finset K).card < (Finset.univ.image grid).card := by
    rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_fin]
    have h₁ := Finset.card_insert_le a ({b,c,e} : Finset K)
    have h₂ := Finset.card_insert_le b ({c,e} : Finset K)
    have h₃ := Finset.card_insert_le c ({e} : Finset K)
    rw [Finset.card_singleton] at h₃
    omega
  obtain ⟨y,hy,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨i,by simpa using hz⟩

theorem isolated (P : K → Prop) (h : ∀ x y, ¬P x → ¬P y → x = y) :
    ∃ e, ∀ x, x ≠ e → P x := by
  by_cases he : ∃ y, ¬P y
  · obtain ⟨e,he⟩ := he
    exact ⟨e,fun x hx => by_contradiction fun hn => hx (h x e hn he)⟩
  · exact ⟨0,fun x _ => by_contradiction fun hn => he ⟨x,hn⟩⟩

theorem slope_unique {I L : Type} [Field L] {x y : L} {a b : Matrix I Unit L}
    (h : a ≠ 0 ∨ b ≠ 0) (hx : a + x • b = 0) (hy : a + y • b = 0) : x = y := by
  have he : (x-y) • b = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel (hx.trans hy.symm)
  rcases smul_eq_zero.mp he with hh|hh
  · exact sub_eq_zero.mp hh
  · rw [hh,smul_zero,add_zero] at hx
    exact (h.elim (fun ha => ha hx) (fun hb => hb hh)).elim

variable [Fintype J] {R : Matrix (Line m) J K} {v u : Matrix J Unit K}
    {B : Support m} {T : Tree B} {b : Right m K} {a : Left m K} {C : Mid m K}
    {t : Fin m → K} {i j : Fin m}

theorem input_exception (hv : col (R*v) i ≠ 0) (u : Matrix J Unit K) :
    ∃ e : K, ∀ x, x ≠ e → col (R*(v+x • u)) i ≠ 0 := by
  apply isolated
  intro x y hx hy
  have hm (x : K) : col (R*(v+x • u)) i = col (R*v) i + x • col (R*u) i := by
    rw [Matrix.mul_add,Matrix.mul_smul]
    rfl
  rw [not_not,hm] at hx hy
  exact slope_unique (Or.inl hv) hx hy

theorem transfer_exception (h : ¬Vanishes a C (R*u) B t) (v : Matrix J Unit K) :
    ∃ e : K, ∀ x, x ≠ e → ¬Vanishes a C (R*(v+x • u)) B t := by
  let f := liftHom m K
  let Y := a.map f * res (C.map f) (displacement B t)
  have he : Y * (R*u).map f ≠ 0 := h
  have hm (x : K) : Y * (R*(v+x • u)).map f =
      Y * (R*v).map f + f x • (Y * (R*u).map f) := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.map_add _ (map_add _),
      Matrix.map_smulₛₗ f f x (map_mul f x),Matrix.mul_add,Matrix.mul_smul]
  apply isolated
  intro x y hx hy
  rw [not_not] at hx hy
  apply f.injective
  exact slope_unique (Or.inr he) ((hm x).symm.trans hx) ((hm y).symm.trans hy)

theorem prepare_five (hg : Function.Injective grid) (hd : 5 ≤ d)
    (hr : col (R*v) T.root ≠ 0) (hi : col (R*v) i ≠ 0) (hj : col (R*v) j ≠ 0)
    (h : ¬Vanishes a C (R*u) (pairMask i j) t) :
    ∃ l : Fin d, let w := v + grid l • u
      col (R*w) T.root ≠ 0 ∧ col (R*w) i ≠ 0 ∧ col (R*w) j ≠ 0 ∧
        ¬Vanishes a C (R*w) (pairMask i j) t := by
  obtain ⟨e,he⟩ := input_exception hr u
  obtain ⟨f,hf⟩ := input_exception hi u
  obtain ⟨g,hg'⟩ := input_exception hj u
  obtain ⟨k,hk⟩ := transfer_exception h v
  obtain ⟨l,hl₁,hl₂,hl₃,hl₄⟩ := avoid_four hg hd e f g k
  exact ⟨l,he _ hl₁,hf _ hl₂,hg' _ hl₃,hk _ hl₄⟩

theorem prepare_trigger {π : Left m K}
    (hg : Function.Injective grid) (hd : 5 ≤ d)
    (hl : Live B (R*v)) (ho : T.Oriented C (R*v))
    (hi : col (R*v) i ≠ 0) (hj : col (R*v) j ≠ 0)
    (hp : π * mask B K = π) (hz : π*(R*v) = 0)
    (hline : OnLine B (R*v) (actual R))
    (hself : ∀ r, B r = true → ¬Witness C (actual R) r r)
    (h : ¬Vanishes (outsideRow π C B) C (R*u) (pairMask i j) t) :
    ∃ l : Fin d, Trigger T (R*(v + grid l • u)) C i j t := by
  obtain ⟨l,hr,hi',hj',hv⟩ := prepare_five (T := T) hg hd (hl _ T.mem) hi hj h
  let w := v + grid l • u
  have hc := hline.coherent w
  obtain ⟨ho',hl'⟩ := oriented_congr hc hl ho hr
  refine ⟨l,trigger ho' hl' hi' hj' hp (coherent_zero hp hz hc) ?_ hv⟩
  intro r hr
  by_contra hne
  exact hself r hr (orient_witness hne)

namespace Atlas
variable [Fintype H] {F : Atlas m H}

theorem Valid.third_progress (h : F.Valid C (R*v) R) (t : Fin m → K)
    (hg : Function.Injective grid) (hd : 5 ≤ d)
    (p : F.Chosen) (hself : ∀ r, F.set p r = true → ¬Witness C (actual R) r r)
    {r q : Line m} (he : F.exteriorTable C (R*v) p r q ≠ 0) :
    ∃ i j, F.active i = true ∧ F.active j = true ∧
      ∃ u : Matrix J Unit K, ∃ l : Fin d, Trigger (F.tree p) (R*(v + grid l • u)) C i j t := by
  obtain ⟨π,hp,hz,i,j,hi,hj,u,hv⟩ := h.third t p he
  exact ⟨i,j,hi,hj,u,prepare_trigger hg hd (fun i hi => h.live i (h.inside p i hi))
    (h.oriented p) (h.live i hi) (h.live j hj) hp hz (h.line p) hself hv⟩

end Atlas
end Rank2.Forest
