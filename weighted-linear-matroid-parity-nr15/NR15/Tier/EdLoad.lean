import NR15.Tier.EbBilling
import NR15.Tier.CqBook
import NR53.BookBudget
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

theorem expand_area (b : pending a = true)
    (w : size (loadPage a) ≤ z.N)
    (p : Prefix z.a z.c z.d z.N (heavy (loadPage a))) (s : ℝ) (u : ℕ) :
    Packing.area (partitionOf a) ≤ localTime s z u := by
  have r := written b
  have t : Prefix z.a z.c z.d z.N (input (loadPage a)) :=
    ⟨p.heavy,p.tail,p.rows,p.cols⟩
  rw [size,r] at w
  rw [input,r] at t
  exact (Packing.area_le (z:=z) w t.heavy t.rows t.cols).trans (local_cap s z u)

theorem small (s : ℝ) (z : Region) (u : ℕ) {n : ℕ} (t : n ≤ 12*z.N) :
    (n:ℝ) ≤ localTime s z u := by
  have k : z.N ≤ areaAt z.a z.c z.d z.N := by unfold areaAt;nlinarith
  apply le_trans _ (local_cap s z u)
  norm_cast
  omega

theorem slots (s : ℝ) (u : ℕ) (w : Prefix z.a z.c z.d z.N (heavy a))
    (l : size a ≤ z.N) (d : (sheet a).1 ≤ z.N+2) : Space a (localTime s z u) := by
  have t := z.shape
  obtain ⟨r,b,y,c⟩ := w
  change (input a).a ≤ z.a at r
  change (input a).b ≤ z.N at b
  change (input a).c ≤ z.c+3 at y
  change (input a).d ≤ z.d+3 at c
  obtain ⟨_,_,_,_,_⟩ := t
  exact ⟨local_budget ..,small s z u (by omega),small s z u (by omega),
    small s z u (by omega),small s z u (by omega)⟩

theorem route_cap (s : ℝ) (u : ℕ) (m : initial a = z.m) (k : count a ≤ z.N) :
    (len a:ℝ) ≤ localTime s z u := by
  have l := z.shape.one
  have q := z.shape.le
  apply small
  unfold len limit
  split <;> omega

variable {I : Type*}

theorem paid_load (a : I → Argument F) (z : I → Region) (s : ℝ) (u : I → ℕ)
    (w : ∀ i, size (loadPage (a i)) ≤ (z i).N)
    (p : ∀ i, Prefix (z i).a (z i).c (z i).d (z i).N (heavy (loadPage (a i)))) :
    Paid F a (fun i => loadPage (a i)) (fun i => localTime s (z i) (u i)) := by
  have h : Budget (fun i => localTime s (z i) (u i)) := fun i => local_budget s _ _
  have q := Fixed.var (F:=F) (X:=Argument F)
  have d := (fixed_page q).fst.snd.snd.neg.both ((fixed_sheet q).fst.eq (.num 0))
  apply Paid.split (p:=fun i => pending (a i)) h (d.paid a h)
  · let L := {i // pending (a i) = true}
    have b : Budget (fun i : L => localTime s (z i) (u i)) := fun i => h i
    have c := paid_expand (fun i : L => a i) (T:=fun i : L => localTime s (z i) (u i))
      (fun i => expand_area i.property (w i) (p i) s (u i))
    exact ((Paid.input.pair c).thenFixed fixed_write b).congr fun i => (loaded i.property).symm
  exact Paid.input.congr fun i => (stable i.property).symm

theorem paid_arrive (a : I → Argument F) (z : I → Region) (s : ℝ) (u : I → ℕ)
    (d : ∀ i, (len (a i):ℝ) ≤ localTime s (z i) (u i))
    (w : ∀ i, size (arrive (a i)) ≤ (z i).N)
    (p : ∀ i, Prefix (z i).a (z i).c (z i).d (z i).N (heavy (arrive (a i)))) :
    Paid F a (fun i => arrive (a i)) (fun i => localTime s (z i) (u i)) :=
  (paid_route a (fun i => local_budget s (z i) (u i)) d).seq (paid_load _ z s u w p)


theorem prepare (w : Directory F J) (s : ℝ) (u : J → ℕ)
    (r : ∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i)) :
    Paid F w.raw (fun i => shortData (w.arg i)) (fun i => localTime s (w.zone i) (u i)) := by
  let z := w.zone
  let T := fun i => localTime s (z i) (u i)
  have p (i : J) : Prefix (z i).a (z i).c (z i).d (z i).N (heavy (w.arg i)) := by
    have b := (r i).panel
    exact ⟨b.heavy,b.tail,b.rows,b.cols⟩
  have d (i : J) : size (w.arg i) ≤ (z i).N := (r i).quota.choose_spec.bound
  have f (i : J) : Heavy.Size (heavy (w.arg i)) := by
    have b := (r i).works
    exact ⟨b.pos,b.width,b.groups,b.purePairs,b.shared,b.firstRows⟩
  have t (i : J) : Space (w.arg i) (T i) := by
    have y := (r i).quota.choose_spec
    exact slots s (u i) (p i) (d i) (y.max.trans (Nat.add_le_add_right y.bound 2))
  have q : Paid F w.raw w.arg T :=
    paid_arrive w.raw w.zone s u (fun i => route_cap s _ (r i).mass (r i).labels) d p
  have y := (paid_heavy w.arg t).seq
    ((NR15.Strip.paid (fun i => heavy (w.arg i)) f).mono (fun i => Mid.pass s _ (p i)))
  exact q.seq ((Paid.input.pair y).seq (paid_data w.arg t _))

end NR53.Recovery.Book.Double

