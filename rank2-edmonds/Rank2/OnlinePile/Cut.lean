import Rank2.OnlinePile.Summary

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}

universe z

/-- Structural calculation only. No field elements are computed by a
parcel. Its contents may include thunks describing future calculations. -/
structure Parcel (α : Type z) where
  val : α
  work : ℕ

abbrev Parcel.step {α : Type z} := @Parcel.mk α

def extent {α : Type z} : List α → Run ℕ
  | [] => .step 0 8
  | _::l => let q := extent l; .step (q.val+1) (q.work+8)

theorem extent_ok {α : Type z} (l : List α) :
    (extent l).val = l.length ∧ (extent l).work = 8*l.length+8 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => simp only [extent,Run.step,ih.1,ih.2,List.length_cons,true_and];omega

@[macro_inline] def preload {α : Type z} {q : α} {r : Code A B} (t : Unit → Parcel α)
    (ht : (t ()).val = q) (hw : (t ()).work+16 ≤ 16384*(n+1))
    (e : ∀ i, i = q → EC r c a) (h : AtLeast r n) : EC r (c+1) (a+1) where
  run g x :=
    let p := t ()
    let y := (e p.val ht).run g x
    ⟨y.val,p.work+16+y.work,y.peak⟩
  ok := by
    intro K _ _ N g x y hx
    have hs := (e _ ht).ok g hx
    exact ⟨hs.rep,hs.peak,paid hs.paid hw (h g y)⟩
  same := by
    intro K _ _ g g' x
    have hs := (e _ ht).same g g' x
    exact ⟨hs.1,congrArg ((t ()).work+16+·) hs.2⟩

open Circuit.Job

def cut {α : Type z} : ℕ → List α → Parcel (List α × List α)
  | 0,l => .step ([],l) 8
  | _+1,[] => .step ([],[]) 8
  | n+1,i::l =>
    let r := cut n l
    .step (i::r.val.1,r.val.2) (r.work+16)

theorem cut_ok {α : Type z} (n : ℕ) (l : List α) :
    (cut n l).val = (l.take n,l.drop n) ∧ (cut n l).work ≤ 16*l.length+8 := by
  induction n generalizing l with
  | zero => simp [cut,Parcel.step]
  | succ n ih =>
    cases l with
    | nil => simp [cut,Parcel.step]
    | cons i l =>
      simp only [cut,Parcel.step,(ih l).1,List.take_succ_cons,List.drop_succ_cons,List.length_cons,
        true_and]
      have := (ih l).2
      omega

structure Group (A : Wire) (m p c b : ℕ) where
  list : Jobs A m p c b
  data : Total m p
  road : UniformForest.Road m

structure Group.Ok (l : List (Work A m p)) (v : Group A m p c b) : Prop where
  view : Jobs.view v.list = l
  covered : v.road.Fits (footprint l)
  stat : Summary l v.data

def group (l : Jobs A m p c b) : Parcel (Group A m p c b) :=
  let q := summarize l
  let r := describe q.val.active
  .step ⟨l,q.val,r.val⟩ (q.work+r.work+24)

theorem grouped (l : Jobs A m p c b) :
    Group.Ok (Jobs.view l) (group l).val ∧
      (group l).work ≤ 512*(m+volume (Jobs.view l)+1) := by
  obtain ⟨hv,hw⟩ := summary l
  have h := described (summarize l).val.active
  refine ⟨⟨rfl,?_,hv⟩,?_⟩
  · rw [←hv.active];exact h.val
  · exact (Nat.add_le_add_right (Nat.add_le_add hw h.work) 24).trans (by omega)

def divide (l : Jobs A m p c b) : Parcel (Group A m p c b × Group A m p c b) :=
  let n := extent l
  let a := cut (n.val / 2) l
  let r := group a.val.1
  let s := group a.val.2
  .step (r.val,s.val) (n.work+a.work+r.work+s.work+64)

theorem divided (l : Jobs A m p c b) :
    Group.Ok (first (Jobs.view l)) (divide l).val.1 ∧
    Group.Ok (last (Jobs.view l)) (divide l).val.2 ∧
    (divide l).work + 16 ≤ 16384*(m+volume (Jobs.view l)+1) := by
  let a := cut ((extent l).val / 2) l
  obtain ⟨hc,hw⟩ := cut_ok ((extent l).val / 2) l
  have h₁ : Jobs.view a.val.1 = first (Jobs.view l) := by
    unfold a
    rw [hc]
    simp only [(extent_ok l).1,List.length_map,Jobs.view,first,half,List.map_take]
  have h₂ : Jobs.view a.val.2 = last (Jobs.view l) := by
    unfold a
    rw [hc]
    simp only [(extent_ok l).1,List.length_map,Jobs.view,last,half,List.map_drop]
  have x := grouped a.val.1
  have y := grouped a.val.2
  rw [h₁] at x
  rw [h₂] at y
  refine ⟨x.1,y.1,?_⟩
  have hx := lengths l
  have hv := volumes (Jobs.view l)
  exact (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (extent_ok l).2.le hw) x.2) y.2) 64) 16).trans
      (by omega)

end Rank2.OnlinePile

