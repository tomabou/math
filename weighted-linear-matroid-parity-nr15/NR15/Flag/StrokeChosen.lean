import NR15.Flag.StrokeSurvey

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open NR53 NR53.Branched NR53.Branched.Events NR53.Forest
open Phase Locations Graph
open Finset Matrix Skew Skew.Hubs Wedge Front Phys Phys.Uncut
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n : ℕ} {A : Mat F r p}
  {t : TreeData} {G : Locations r t.1 (Forest.count t+1)}
  {S S₀ : Selection r} {J : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {M L N : ℕ} {f : Fin (Forest.count t+1) → ℕ} {key : Depot F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {e : Reprice.Task (Ordinary.Name p S₀) n}
  {s : S ⊆ S₀} {K : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {B : RankedGrid F}

open NR15.Flag.Decision (chosen lift)

variable (b : ForSet r t S G) (v : sign S w)
    (u : ∀ d ≤ M, (fun i : Fin (Forest.count t+1) => Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) d i.val) =
      G.width S (fun i => min d (f i)))
    (lim : G.Maxima A (fun i : Fin p => a i.val) (readTree r t) J S f)
    (h : Feasible A (fun i : Fin p => a i.val) (readTree r t) J S)

include b v u
theorem at_site {k} (k₀ : Branched.Extreme G S f k) : chosen (((Forest.request r p a t w),key) : Branched.Job F) M = min M (f k) := by
  obtain ⟨e,r₀⟩ := k₀
  have c : (Forest.planTo (Forest.request r p a t w) M).1.2 = true ↔ (G.nodes S).special S.card := b.special v
  have l (i : Fin (Forest.count t+1)) : (Forest.planTo (Forest.request r p a t w) M).2.2.1 i.val = true ↔ i ∈ G.pick S := b.pick_eq v i
  let j := largest (Forest.planTo (Forest.request r p a t w) M).2.2.1 (grade (Forest.planTo (Forest.request r p a t w) M) (Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M)) (Forest.count t+1)
  have q : j < Forest.count t + 1 :=
    (largest_bound _ _ _).elim id (fun a => a.trans_lt (Nat.succ_pos _))
  let i : Fin (Forest.count t+1) := ⟨j,q⟩
  have a₁ := largest_spec (Forest.planTo (Forest.request r p a t w) M).2.2.1 (grade (Forest.planTo (Forest.request r p a t w) M) (Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M)) (Forest.count t+1) k.val k.isLt ((l _).mpr e)
  have w₁ : i ∈ G.pick S := (l _).mp a₁.1
  have g : grade (Forest.planTo (Forest.request r p a t w) M) (Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M) k.val ≤ grade (Forest.planTo (Forest.request r p a t w) M) (Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M) i.val := a₁.2
  have m (s : Fin (Forest.count t+1)) (p₁ : s ∈ G.pick S) : (Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M) s.val = min M (f s) := by
    have w := congrFun (u M le_rfl) s
    simpa only [Locations.width,ite_eq_left p₁] using w
  change (Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M) i.val = min M (f k)
  rw [m i w₁]
  unfold grade at g
  rw [m k e,m i w₁] at g
  by_cases s : (G.nodes S).special S.card
  · rw [ite_eq_left s] at r₀
    rw [ite_eq_left (c.mpr s),ite_eq_left (c.mpr s)] at g
    exact le_antisymm (min_le_min_left M (r₀ i w₁)) (by omega)
  · rw [ite_eq_right s] at r₀
    rw [ite_eq_right (mt c.mp s),ite_eq_right (mt c.mp s)] at g
    exact le_antisymm (by omega) (min_le_min_left M (r₀ i w₁))


include lim in
theorem choice : ∃ k, Branched.Extreme G S f k ∧ chosen (((Forest.request r p a t w),key) : Branched.Job F) M = min M (f k) := by
  have z : ∃ k, Branched.Extreme G S f k := by
    by_cases e : (G.nodes S).special S.card
    · obtain ⟨k,q,r⟩ := exists_max_image (G.pick S) f (Sites.nonempty b.reduced)
      exact ⟨k,q,by rw [ite_eq_left e];exact r⟩
    obtain ⟨k,q,_,r⟩ := lim.minimum b.reduced
    exact ⟨k,q,by rw [ite_eq_right e];exact r⟩
  obtain ⟨k,g⟩ := z
  exact ⟨k,g,at_site b v u g⟩

include lim in
theorem interval (positive : 0 < M) :
    0 < chosen (((Forest.request r p a t w),key) : Branched.Job F) M ∧ chosen (((Forest.request r p a t w),key) : Branched.Job F) M ≤ M := by
  obtain ⟨k,g,r⟩ := choice b v u lim
  rw [r]
  exact ⟨lt_min positive (lim k g.1).pos,min_le_left ..⟩

omit b v in
theorem reduce {d : ℕ} (l : d ≤ M) :
    clip (Forest.count t+1) d (Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M) = Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) d := by
  funext i
  by_cases e : i < Forest.count t + 1
  · let j : Fin (Forest.count t+1) := ⟨i,e⟩
    rw [clip,tab_in _ _ e]
    change min d ((Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) M) j.val) = Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) d j.val
    rw [congrFun (u _ le_rfl) j,congrFun (u d l) j]
    simp only [Locations.width]
    split
    · rw [← min_assoc,min_eq_left l]
    exact Nat.min_zero _
  simp only [clip,Branched.measure,Locations.Limits.values,Branched.fitTable,tab,
    show (Forest.planTo (Forest.request r p a t w) d).2.1.1 = Forest.count t+1 from rfl,ite_eq_right e]

omit v in
theorem next {d : ℕ} (l : d ≤ M) :
    readTree r (t.1,(lift (((Forest.request r p a t w),key) : Branched.Job F) d).2.2) =
      G.move ((readTree r t)) (G.width S (fun i => min d (f i))) := by
  rw [← u d l]
  exact b.motion _

omit v in
theorem amounts {d : ℕ} (l : d ≤ M) :
    charges S ((readTree r t)) (readTree r (t.1,(lift (((Forest.request r p a t w),key) : Branched.Job F) d).2.2)) (Stroke.uplift S (lift (((Forest.request r p a t w),key) : Branched.Job F) d).2.1) d := by
  intro i
  let k := G.site i.val
  have q : Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) d k.val ≤ d := by
    have s := congrFun (u d l) k
    rw [s,Locations.width]
    split <;> [exact min_le_left _ _; exact Nat.zero_le _]
  have y : (Branched.planAt (((Forest.request r p a t w),key) : Branched.Job F) d).2.1.2.1 i.val.val = k.val := (b.seat i.val).symm
  change (readTree r t).price i.val - (Forest.uplift r (Branched.planAt (((Forest.request r p a t w),key) : Branched.Job F) d) i.val.val:ℤ) = _
  rw [show readTree r (t.1,(lift (((Forest.request r p a t w),key) : Branched.Job F) d).2.2) = G.move ((readTree r t)) (fun j => Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) d j.val) from
    b.motion _,Forest.uplift,tab_in _ _ i.val.isLt,y]
  change (readTree r t).price i.val - ((d-Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) d k.val:ℕ):ℤ) =
    (readTree r t).price i.val + Branched.measure (((Forest.request r p a t w),key) : Branched.Job F) d k.val - d
  omega

omit v in
include h lim in
theorem feasible {d : ℕ} (l : d ≤ M) :
    Feasible A (fun i : Fin p => a i.val) (readTree r (t.1,(lift (((Forest.request r p a t w),key) : Branched.Job F) d).2.2)) J S := by
  rw [next b u l]
  exact (lim.apply b.fits h (fun _ _ => min_le_right _ _)).2

end NR15.Flag.Stroke
