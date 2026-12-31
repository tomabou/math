import Rank2.UniformGrid.Augment

/-! The grid attains the symbolic optimum for each permitted support.
In particular a rank maximum with least active mask recovers First. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.UniformGrid
open Matrix Pencil Grid
variable {n p m : ℕ} {K : Type} [Field K]

def shift (a : Data n p m K) (x y : Fin m → K) (i : Fin m) (t : Tag) :=
  block a (Function.update x i (first K t)) (Function.update y i (second K t))

def columns (p : ℕ) (i : Fin m) : Finset (Side p m) := {.inr (i,0),.inr (i,1)}

theorem columns_iff (p : ℕ) (i : Fin m) (q : Line m) :
    (Sum.inr q : Side p m) ∈ columns p i ↔ q.1 = i := by
  rcases q with ⟨k,t⟩
  simp [columns]
  by_cases h : k = i
  · have : t = 0 ∨ t = 1 := by omega
    simp [h,this]
  · simp [h]

theorem two (a : Data n p m K) (x y : Fin m → K) (i : Fin m) (hx : x i = 1) :
    Three.Changes (columns p i) (y i) (block a x y)
      (shift a x y i 0) (shift a x y i 1) (shift a x y i 2) := by
  refine ⟨Finset.card_le_two,?_,?_⟩
  · rintro (j|j) (q|q) h
    · simp [columns] at h
    · have he := (columns_iff p i q).mp h
      simp [block,shift,he,first,second]; exact mul_comm _ _
    · simp [columns] at h
    · have he := (columns_iff p i q).mp h
      simp [block,shift,he,hx,first,second]
  · rintro (j|j) (q|q) h
    · simp [shift,block]
    · have he := mt (columns_iff p i q).mpr h
      simp [block,shift,he]
    · simp [shift,block]
    · have he := mt (columns_iff p i q).mpr h
      simp [block,shift,he]

theorem step (a : Data n p m K) (x y : Fin m → K) (i : Fin m) (hx : x i = 1) :
    ∃ t : Tag, (block a x y).rank ≤ (shift a x y i t).rank := by
  rcases Three.three_ranks (two a x y i hx) with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem partial_hit (a : Data n p m K) (s : Finset (Fin m)) (x y : Fin m → K)
    (hx : ∀ i ∈ s, x i = 1) :
    ∃ c : Word m, (block a x y).rank ≤
      (block a (patch s c (first K) x) (patch s c (second K) y)).rank := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have he : ∀ (h : Tag → K) (v : Fin m → K) (c : Word m), patch ∅ c h v = v := by
      intro h v c; funext i; simp [patch]
    exact ⟨fun _ => 0,by rw [he,he]⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht⟩ := step a x y i (hx i (Finset.mem_insert_self _ _))
    have h₁ : ∀ j ∈ s, Function.update x i (first K t) j = 1 := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hji]
      exact hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨c,hc⟩ := ih _ (Function.update y i (second K t)) h₁
    refine ⟨Function.update c i t,?_⟩
    rw [patch_insert hi,patch_insert hi]
    exact ht.trans hc

theorem hit (a : Data n p m K) (s : Support m) (y : Fin m → K) :
    ∃ c : Word m, active c ≤ s ∧
      (block a (fun _ => 1) (masked s y)).rank ≤ (readout a c).rank := by
  let S := Finset.univ.filter fun i => s i = true
  obtain ⟨c,hc⟩ := partial_hit a S (fun _ => 1) (masked s y) (fun _ _ => rfl)
  let d : Word m := fun i => if s i then c i else 0
  have h₁ : patch S c (first K) (fun _ => 1) = fun i => first K (d i) := by
    funext i
    cases he : s i <;> simp [S,patch,d,he,first]
  have h₂ : patch S c (second K) (masked s y) = fun i => second K (d i) := by
    funext i
    cases he : s i <;> simp [S,patch,d,he,second,masked]
  rw [h₁,h₂] at hc
  refine ⟨d,?_,hc⟩
  intro i
  cases he : s i <;> simp [active,d,he]

theorem attain (a : Data n p m K) (s : Support m) :
    ∃ c : Word m, active c ≤ s ∧ 2*m + Pencil.rank a s ≤ (readout a c).rank := by
  let f := liftHom m K
  have hm : masked s (generic s K) = generic s K := by
    funext i
    cases hi : s i <;> simp [masked,generic,hi]
  obtain ⟨c,hc,hmax⟩ := hit (transport f a) s (generic s K)
  rw [hm,affine] at hmax
  refine ⟨c,hc,?_⟩
  have hd := rank_map_le (readout a c) f
  rw [map_readout] at hd
  unfold Pencil.rank fracRank
  rw [symbolic_formula]
  exact hmax.trans hd

def score (a : Data n p m K) (c : Word m) := (readout a c).rank

theorem canonical (a : Data n p m K) (d : Word m)
    (high : ∀ c : Word m, score a c ≤ score a d)
    (least : ∀ c : Word m, score a c = score a d → Support.Precedes (active d) (active c)) :
    score a d - 2*m = Pencil.rank a (Support.all m) ∧ Pencil.First a (active d) := by
  obtain ⟨c,_,hc⟩ := attain a (Support.all m)
  have h₁ : 2*m + Pencil.rank a (Support.all m) ≤ score a d := hc.trans (high c)
  have h₂ : score a d ≤ 2*m + Pencil.rank a (active d) := point_upper a d
  have h₃ := Pencil.rank_mono a (Support.le_all (active d))
  refine ⟨by omega,Pencil.first_iff.mpr ⟨by omega,?_⟩⟩
  intro s hs
  obtain ⟨e,he,hr⟩ := attain a s
  change _ ≤ score a e at hr
  have hlo := high e
  have hp := least e (by omega)
  intro i hi
  have heq : ∀ j, j < i → active d j = active e j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      exact le_antisymm (hp _ (fun l hl => ih l hl (hl.trans hj))) ((he j).trans_eq (hi j hj).symm)
  exact (hp i heq).trans (he i)

end Rank2.UniformGrid
