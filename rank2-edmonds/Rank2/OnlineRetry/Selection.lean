import Rank2.OnlineRetry.Ticket

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}

variable {f : Log m}
noncomputable abbrev grouped (Y : Memory m p) (f : Log m) (s : ℕ) :=
  batch (record Y f).1 s

noncomputable def location (Y : Memory m p) (f : Log m) (s : ℕ) :
    ↥(grouped Y f s).keep ↪ Fin m :=
  (Function.Embedding.subtype _).trans (UniformForest.Reader.positions Y)

@[macro_inline] def wanted (l : Layout Y) (f : Log m) : Support m :=
  fun i => if l.occupied i then (f.get i).1.isSome else false

theorem inOrder (l : Layout Y) (f : Log m) :
    (roster (wanted l f)).val =
      ((ordered Finset.univ).filter (marks (record Y f).1)).map (atRoot Y) := by
  have h : Aligned (UniformForest.Reader.positions Y) := fun _ => rfl
  have he := h.listed _ l.occupied_iff
  change axesList l.occupied = (ordered Finset.univ).map (atRoot Y) at he
  have hw : wanted l f = fun i => (f.get i).1.isSome && l.occupied i := by
    funext i; unfold wanted; cases l.occupied i <;> simp
  rw [(roster_ok _).val,hw,axesList,←List.filter_filter]
  unfold axesList at he
  rw [he,List.filter_map]
  rfl

theorem length (l : Layout Y) (f : Log m) :
    (roster (wanted l f)).val.length = (varied (record Y f).1).card := by
  rw [inOrder,List.length_map]
  exact (SortedCap.flagged_size (marks _)).symm

theorem aligned (Y : Memory m p) (f : Log m) (s : ℕ) :
    Aligned (location Y f s) := fun _ => rfl

@[macro_inline] def subset (l : Layout Y) (f : Log m) (s : ℕ) : Run (Bool × Support m) :=
  let z := roster (wanted l f)
  let k := OnlinePile.extent z.val
  let p := OnlinePile.cut s z.val
  let u := castMask p.val.1
  .step (decide (s ≤ k.val),u.val) (z.work+k.work+p.work+u.work+32)

theorem subset_ok (l : Layout Y) (f : Log m) (s : ℕ) :
    Post (subset l f s) (400*(m+1)) 0 (fun v =>
      v.1 = decide (s ≤ (varied (record Y f).1).card) ∧
      Jobs.Occupies (location Y f s) v.2) := by
  classical
  unfold subset
  let z := roster (wanted l f)
  refine ⟨⟨?_,?_⟩,?_,le_rfl⟩
  · simp only [Run.step,(OnlinePile.extent_ok _).1,length]
  · intro i
    simp only [Run.step,(cast_ok _).1,(OnlinePile.cut_ok _ _).1,inOrder,
      ←List.map_take,subsetMask,decide_eq_true_eq,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,List.mem_toFinset.mpr hj⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨j.val,List.mem_toFinset.mp j.property,rfl⟩
  · have hl : z.val.length ≤ m := by
      unfold z;rw [(roster_ok _).val,axes_length];exact room _
    have hw : z.work ≤ m*192+16 := (roster_ok _).work
    have hc := (OnlinePile.cut_ok s z.val).2
    change z.work+_+_+_+_ ≤ _
    rw [(OnlinePile.extent_ok _).2,(cast_ok _).2,(OnlinePile.cut_ok _ _).1]
    simp only [List.length_take]
    unfold z at *
    omega

end Rank2.OnlineRetry

