import Rank2.Forest.Columns
import Rank2.Forest.Cross

/-!
# Recording a violation through a possible merger

For a temporarily excluded tree its external witness touches one extra
point t. Instead of a linear combination of coefficients independent of
the value at t, store two failed tests on the very same pair. One uses
the value of the observed row at t and the other replaces it by zero.
The failed coefficients need not be the same. Later one of these two
tests still applies, according as t has joined the source tree or not.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {I H J K : Type} [Field K] {D T A B : Support m}
    {u v : Fin m} {C : Mid m K} {a a' : Left m K} {b : Right m K}
    {R : Matrix (Line m) J K}

def Breach (a : Left m K) (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K)
    (u v : Fin m) :=
  ∃ c, ¬Local a C (extend b (actual R) c) (pairMask u v)

theorem Breach.replace (h : Breach a C b R u v)
    (hu : row a u = row a' u) (hv : row a v = row a' v) :
    Breach a' C b R u v := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun he => hc (local_rescale he (fun _ e => e) (x := 1) (y := 1) ?_ (by simp))⟩
  intro i hi
  rw [one_smul]
  rcases pair_cases hi with rfl|rfl <;> assumption

theorem no_breach (hl : Live D b) (hn : ∀ i j, D i = true → D j = true → ¬Breach a C b R i j) :
    Tests D a C b (actual R) := by
  have h (c : Option J) : Local a C (extend b (actual R) c) D := by
    have he (i j) (hi : D i = true) (hj : D j = true) :
        Local a C (extend b (actual R) c) (pairMask i j) :=
      by_contradiction (fun hm => hn i j hi hj ⟨c,hm⟩)
    exact ⟨fun i hi => (he i i hi hi).single i (by simp [pairMask]),
      fun i j hij hi hj => (he i j hi hj).pair i j hij (by simp [pairMask]) (by simp [pairMask])⟩
  exact ⟨hl,h none,fun c => h (some c)⟩

theorem breach_of_outer (hl : Live D b) (hu : D u = true) (hv : D v = true)
    (hne : u ≠ v) (he : Exterior C (actual R) u v)
    (hz : orient C b u v = 0 ∨ orient C b v u = 0)
    (ha : row a u ≠ 0) : Breach a C b R u v := by
  by_contra hn
  have ht : Tests (pairMask u v) a C b (actual R) := by
    have hh (c : Option J) : Local a C (extend b (actual R) c) (pairMask u v) :=
      by_contradiction fun hm => hn ⟨c,hm⟩
    exact ⟨fun i hi => hl i (by rcases pair_cases hi with rfl|rfl <;> assumption),
      hh none,fun c => hh (some c)⟩
  obtain ⟨h₁,h₂⟩ := (ht.exterior (by simp [pairMask]) (by simp [pairMask]) hne he).resolve_left ha
  exact hz.elim h₁ h₂

theorem row_masked (a : Left m K) (T : Support m) (u : Fin m) :
    row (a * mask T K) u = if T u then row a u else 0 := by
  ext i j
  cases he : T u <;> simp [he]

theorem row_complement (a : Left m K) (B : Support m) (u : Fin m) :
    row (a * (1-mask B K)) u = if B u then 0 else row a u := by
  rw [Matrix.mul_sub,Matrix.mul_one]
  ext i j
  cases he : B u <;> simp [he]

/-- A record is meaningful when the source and target trees are disjoint. -/
structure Record (D T : Support m) (a : Left m K) (C : Mid m K) (b : Right m K)
    (R : Matrix (Line m) J K) (u v : Fin m) : Prop where
  inTarget : T u = true
  first : D u = true
  second : D v = true
  full : Breach a C b R u v
  part : Breach (a * mask T K) C b R u v

theorem Record.breach (h : Record D T a C b R u v) (hd : Apart T B) :
    Breach (a * (1-mask B K)) C b R u v := by
  have hu := hd u h.inTarget
  cases hv : B v
  · exact h.full.replace (by rw [row_complement,hu]; rfl) (by rw [row_complement,hv]; rfl)
  · have ht : T v = false := hd.symm v hv
    exact h.part.replace (by rw [row_complement,row_masked,h.inTarget,hu]; rfl)
      (by rw [row_complement,row_masked,hv,ht]; rfl)

theorem Record.witness [Fintype J] {w : Matrix J Unit K} {t : Fin m → K}
    (h : Record D T a C (R*w) R u v) (hd : Apart T B) :
    SmallWitness D (a * (1-mask B K)) C R t := by
  classical
  obtain ⟨c,hc⟩ := h.breach hd
  refine ⟨u,v,h.first,h.second,?_⟩
  cases c with
  | none => exact ⟨w,fun he => hc he.local_conditions⟩
  | some c =>
    refine ⟨unitProbe c,?_⟩
    rw [mul_unitProbe]
    exact fun he => hc he.local_conditions

namespace Atlas
variable {F : Atlas m H} [Fintype H] {p : Line m} {i : H}

theorem Valid.record (h : F.Valid C b R) (hp : F.set i p.1 = true)
    (he : (a * F.Q C b) () p ≠ 0) :
    ∃ u v, Record F.active (F.set i) a C b R u v := by
  by_cases hm : ∃ u v, F.set i u = true ∧ F.set i v = true ∧ Breach a C b R u v
  · obtain ⟨u,v,hu,hv,hb⟩ := hm
    exact ⟨u,v,hu,h.inside _ _ hu,h.inside _ _ hv,hb,hb.replace
      (by rw [row_masked,hu]; rfl) (by rw [row_masked,hv]; rfl)⟩
  have hl : Live (F.set i) b := fun u hu => h.live u (h.inside _ _ hu)
  have ht : Tests (F.set i) a C b (actual R) :=
    no_breach hl (fun u v hu hv hb => hm ⟨u,v,hu,hv,hb⟩)
  have ho := h.oriented i
  cases hs : F.selected i
  · rw [h.raw_entry hs hp] at he
    have hn : row a p.1 ≠ 0 := fun hz => he (congrArg (fun z : Cov K => z () p.2) hz)
    have hall := ho.all (fun _ e => e) ht hp hn
    have outer : ∃ u v, F.set i u = true ∧ F.active v = true ∧ F.set i v = false ∧
        Exterior C (actual R) u v ∧ (orient C b u v = 0 ∨ orient C b v u = 0) := by
      have hc := h.closed i hs
      cases hc with
      | two he' => exact (hn (ho.rank_exclude (fun _ e => e) ht he' _ hp)).elim
      | self hm' he' => exact (hn (ho.block_exclude (fun _ e => e) ht hm' he' _ hp)).elim
      | probe c he' => exact (hn (ho.failed_probe (fun _ e => e) ht c he' _ hp)).elim
      | retained W U c hw hl' hu hx =>
        have hf : Obstruction (F.set i) (F.set i) (F.tree i) C b R :=
          .retained W U c hw hl' hu hx
        exact (hn (hf.excludes ho (fun _ e => e) ht _ hp)).elim
      | external hu hv hn hex hz => exact ⟨_,_,hu,hv,hn,hex,hz⟩
    obtain ⟨u,v,hu,hv,hne,hc,hz⟩ := outer
    have hu' := h.inside i u hu
    have hn' : u ≠ v := by intro e; subst v; rw [hu] at hne; contradiction
    refine ⟨u,v,hu,hu',hv,breach_of_outer h.live hu' hv hn' hc hz (hall u hu),
      breach_of_outer h.live hu' hv hn' hc hz ?_⟩
    rw [row_masked,hu]
    exact hall u hu
  · have hh := (h.on_tree (a := a) ⟨i,hs⟩).mpr (ho.predict (fun _ e => e) ht)
    exact (he (hh p hp)).elim

end Atlas
end Rank2.Forest
