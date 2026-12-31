import NR53.TieLabFeedFinal
import NR53.ReaderRunReask

/-! All future calls can use the complete index certificate produced by a compressed sheet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {E : ℕ} {z : Data F}
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}
open Phys.Reader
variable {M : ℕ}

theorem shelf_invoice {d₀ : Depot F} (t : Sheet F)
    (f : Slim.Fits (Restart.slotInput t))
    (q : Restart.Invoice δ p r d₀ t)
    (g : Rounds.ArchiveSpace (u^12) N d₀.1.1.1.1.1 d₀.1.1.1.1.2
      (tickets d₀) (Phys.Roll.depth (unroll d₀))) :
    Shelf (Restart.resume t) u N (Restart.slotInput t) := by
  refine ⟨f,(fun r p l w => Window.access_sheet t r p l w f),
    q.build.trans (memory_le g),?_⟩
  exact q.tariff.trans ((Nat.add_le_add g.books_log g.logs).trans_eq (by ring))

set_option maxHeartbeats 650000 in
theorem shelf_sheet {d₀ : Depot F} {b : Addr} {l l' : Answer} {y₀ : Tableau F}
    {A₀ : Mat F r p} {w₀ : Fin p → ℤ} {L₀ : Prices r h}
    {J K : Selection p} {S T : Selection r} {f₀ : Packing.IndexStack F}
    (q : Branched.Full A₀ w₀ L₀ J S l (d₀,y₀,b) f₀) (h : anchored d₀)
    (s : Rounds.Summed d₀) (v : Masks l' K T) (z : Tight A₀ w₀ L₀ J S K T)
    (g : Rounds.ArchiveSpace (u^12) N d₀.1.1.1.1.1 d₀.1.1.1.1.2
      (tickets d₀) (Phys.Roll.depth (unroll d₀))) :
    let t := sheet r p d₀ b l l' y₀
    Shelf (Restart.resume t) u N (Restart.slotInput t) :=
  shelf_invoice _ (Restart.slots_fit q h v z) (Restart.invoice twelfth q h v z s) g

/-! Issue an archive with the same linear-in-rank reader bound on every ordinary branch. -/
theorem shelf_returned (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (survey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) (l : N ≤ M) (b : 165 ≤ M) :
    Shelf (routine solver (a,s)).2.2 a.2.1.1 M (stand solver (a,s)) := by
  have o := posted issuer g (unpack q) v
  have f := fit_after issuer g (unpack q) v
  refine ⟨f,access f,?_,after_tariff issuer g q v l b⟩
  have j := o.pages.trans (Nat.le_add_right _ 2)
  exact (books_bound (stand solver (a,s)).1 o.size o.rows o.count j).trans
    (memory_le (following q l b))

theorem shelf_update (q : InView (survey F) a s N A w L)
    (v : Decoder k δ d) (e : Open a A w L s) (l : N ≤ M) (b : 165 ≤ M) :
    Shelf (update d a s).2 a.2.1.1 M (Restart.slotInput (book d a s)) := by
  have mask : Masks (update d a s).1 (selected a (update d a s)) (live a (update d a s)) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  exact shelf_sheet q.full q.ordered q.sums mask (e.tie v) (previous q l b)

/-! Initialize the sparse search from any current surface by one stationary compression. The old page stack need not be an input. -/
def refreshed (a : Settings) (s : State F) : State F :=
  (s.1,Restart.resume (frame a s))

def firstMap (a : Settings) (s : State F) := Restart.slotInput (frame a s)

theorem same_mask (a : Settings) (s : State F) : Masks s.1 (selected a s) (live a s) :=
  ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩

theorem stationary (q : Current a A w L s) :
    Current a A w L (refreshed a s) ∧ height (refreshed a s) ≤ height s ∧
      width (refreshed a s) ≤ width s := by
  obtain ⟨_,y,o,t,d⟩ := Restart.resumes q.full q.ordered (same_mask a s) (Tight.refl q.valid.basis)
  have f : Rounds.Summed (refreshed a s).2.1.1 :=
    Rounds.summed_after (Restart.rejoin (Restart.along (frame a s)))
  exact ⟨⟨q.valid,y,o,f,(Nat.mul_le_mul_left 5 t).trans q.rows,q.entry⟩,t,d⟩

/-! Both archive size guards are reestablished by stationary compression, independently of previous unary chains. -/
theorem refreshed_room (q : Current a A w L s) (r : Rescan.Room a s N) :
    Rescan.Room a (refreshed a s) N := by
  obtain ⟨_,b,c⟩ := stationary q
  obtain ⟨g,z,u,t,j⟩ := r
  constructor <;> omega

theorem refreshed_light (q : Current a A w L s) (r : Rescan.Room a s N) :
    Rescan.Light (refreshed a s) N := by
  have t := (stationary q).1
  have z : runsReady (refreshed a s).2.1.1 := t.full.reader_ready t.sums
  have f := (tickets_le _).trans ((Collect.Rapid.Good.count z).trans_le
    ((Restart.resumed_branches (frame a s)).trans (q.full.tenfold q.ordered)))
  have u := r.span
  exact f.trans ((by omega : 10*width s ≤ 152*N).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos N)))

theorem refreshed_depth (q : Current a A w L s) (r : Rescan.Room a s N) :
    DepthFit (refreshed a s) N := by
  have p := (stationary q).2.2
  have b := r.span
  have t := (resumed_count (frame a s)).trans (q.full.tenfold q.ordered)
  apply depth_convert (x:=rejoin (along (frame a s))) rfl
  · omega
  exact t.trans (by change 10*width s ≤ N;omega)

end NR53.Branched.Rescan.Renew.Feed
