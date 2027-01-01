import FastLDMI.Gate.Paid.Word
import FastLDMI.Gate.View.Verified

/-! # Reaching the partial view execution from a recorded service word

Decoding an actual form entry recovers both the issuing search and its
exact input. The view can then be replayed, with the clock charged to the
entry itself, without a default at any child call.
-/
namespace FastLDMI.Gate.Paid
open Global Global.Finder Arbor CallTree
open ServiceSteps Audit
noncomputable section
set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

section Paths
open Audit.DemandTrace
variable {T I K : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]
variable {mate : Axes T I → Axes T I} {X : Store (Axes T I) K}
    {A : Square T I K} {z : Axes T I → Spoke.Cell (Axes T I) K} {g : ℕ}

theorem form_calls {p : DemandTrace.Path T I K} (e : .form mate X A z g ∈ p) :
    .form mate X A z g ∈ calls p :=
  List.mem_filter.mpr ⟨e,rfl⟩

theorem form_prepare (c : Device T I K n) (x : Cache.Rig.Request T I K) :
    .form mate X A z g ∉ (DemandTrace.prepare c x).path := by
  rcases x with ⟨X',C,rest⟩
  intro e
  have h := form_calls e
  rw [prepare_calls] at h
  split at h <;> simp only [List.mem_singleton, List.not_mem_nil, reduceCtorEq] at h

theorem form_solve (c : Device T I K n) (x : Cache.Rig.Exposed T I K)
    (a : Gate.View.safe c.settings x)
    (e : .form mate X A z g ∈ (DemandTrace.solve c x).path) :
    Gate.View.Safe c.settings mate X A z g := by
  rcases x with ⟨X',A',z',live,g',lim⟩
  have h := form_calls e
  rw [solve_calls] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · cases h
    exact a
  · cases h

end Paths

variable {K : Type} {m i : ℕ} [Field K] [DecidableEq K]
local notation "T" => Tips m i
local notation "I" => Fin i

theorem marked_entry (s : Setup m i K) (w : ServiceSteps.Item m i K)
    {a : DemandTrace.Item T I K}
    (no : ∀ x, a ∉ (DemandTrace.prepare s.device x).path)
    (e : .entry a ∈ unwrap s w) : marker w = some .solve := by
  cases w with
  | procedure t =>
    cases t with
    | solve x => rfl
    | prepare x =>
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
      cases eq
      exact (no x hb).elim
    | _ => simp only [unwrap,List.mem_singleton,reduceCtorEq] at e
  | _ => simp only [unwrap,List.mem_singleton,reduceCtorEq] at e

theorem form_origin (s : Setup m i K) (p : Bank m i K) (u : Roster.Word m i K)
    {mate : Axes T I → Axes T I} {X : Store (Axes T I) K}
    {A : Square T I K} {z : Axes T I → Spoke.Cell (Axes T I) K} {g : ℕ}
    (e : .entry (.form mate X A z g) ∈ (enterWord p s u).code) :
    ∃ (α : I → ℤ) (x : Cache.Rig.Exposed T I K),
      u = .service (.batch α) (some (.solve x)) := by
  rw [enter_eq] at e
  obtain ⟨w,hw,q⟩ := List.mem_flatMap.mp e
  apply classify_solve
  rw [← marker_word p s u]
  exact List.mem_filterMap.mpr ⟨w,hw,marked_entry s w (form_prepare s.device) q⟩

theorem form_word (s : Setup m i K) (p : Bank m i K) (u : Roster.Word m i K)
    (h : ∀ (α : I → ℤ) (x : Cache.Rig.Exposed T I K),
      u = .service (.batch α) (some (.solve x)) → Gate.View.safe s.device.settings x) :
    ∀ mate X A z g, .entry (.form mate X A z g) ∈ (enterWord p s u).code →
      Gate.View.Safe s.device.settings mate X A z g := by
  intro mate X A z g e
  obtain ⟨α,x,rfl⟩ := form_origin s p u e
  apply form_solve s.device x (h α x rfl)
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
  cases eq
  exact hb

theorem form_paid (s : Setup m i K) (p : Bank m i K) (u : Roster.Word m i K)
    (h : ∀ (α : I → ℤ) (x : Cache.Rig.Exposed T I K),
      u = .service (.batch α) (some (.solve x)) → Gate.View.safe s.device.settings x)
    {mate : Axes T I → Axes T I} {X : Store (Axes T I) K}
    {A : Square T I K} {z : Axes T I → Spoke.Cell (Axes T I) K} {g : ℕ}
    (e : .entry (.form mate X A z g) ∈ (enterWord p s u).code) (v : Platter.View (Axes T I) K)
    (t : ℕ) :
    (Gate.View.form s.device.settings mate X A z g).run v t ↔
      (Platter.Concrete.form s.device.settings mate X A z g).val = v ∧
      ServiceSteps.price p s (.entry (.form mate X A z g)) = t :=
  Gate.View.form_iff (form_word s p u h mate X A z g e) v t

end
end FastLDMI.Gate.Paid
