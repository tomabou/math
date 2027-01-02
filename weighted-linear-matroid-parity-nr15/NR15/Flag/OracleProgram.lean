import NR15.Flag.Dispatch
import NR53.ReaderRunReask

/-! Run and materialize the chosen tight exchange at its original
numerical address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Rack NR53.Ordinary NR53.Recovery NR53.Recovery.Extract
open NR53.Recovery.Book NR53.Substitute.Pool NR53.Packing NR53.Branched
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {C : I → Command F} {T : I → ℝ} {Z : I → Region}

def steps (δ : ℝ) (c : Command F) :=
  Route.singleTime (2+δ) (rack c).baseInput (rack c).start (width c.2.2.2.2.2 (rack c))

structure Fit (δ : ℝ) (c : Command F) (z : Region) (t : ℝ) : Prop where
  setup : startTime c ≤ t
  area : ((rack c).r:ℝ)*spanSize (rack c).baseInput ≤ t
  loop : steps δ c ≤ t
  recover : target δ z.m z.N ≤ t
  unpack : ((keys c).1.1:ℝ)+(keys c).1.2+1 ≤ t

def legal (c : Command F) (z : Region) :=
  0 < (rack c).r ∧ ∃ (e : ℕ) (A : Mat F c.2.2.1.1 c.2.1.1.2) (w : Fin c.2.1.1.2 → ℤ)
    (P : NR53.Prices c.2.2.1.1 e), Packing.Sound.{1} c z A w P

theorem paid (d : 0 < δ) (a : ∀ i, legal (C i) (Z i)) (b : ∀ i, Fit δ (C i) (Z i) (T i)) :
    Paid F C (fun i => reply d (C i)) T := by
  let X := fun i => rack (C i)
  let H := fun i => width (C i).2.2.2.2.2 (X i)
  have l : Budget T := fun i =>
    (le_add_of_nonneg_left (by positivity)).trans (b i).unpack
  have j := (pay_job.pull C).mono (fun i => (b i).setup)
  have p := fun i => (a i).1
  have e := j.snd.snd.fst.seq (Loom.enter X p (fun i => (b i).area))
  have t := Fixed.var (F:=F) (X:=Bool × ℕ)
  have h : Paid F C H T :=
    (j.snd.snd.snd.snd.snd.pair e.fst.fst.fst.fst).thenFixed
      (Fixed.branch t.fst t.snd (.num 1)) l
  have f : Paid F C (fun i => passed (C i)) T :=
    (e.pair h).seq ((Route.paid_follow d (fun i => (X i).baseInput)
      (fun i => (X i).start) H (fun i => valid _ (X i).sized) p).mono (fun i => (b i).loop))
  have r : Paid F (fun i => (packets (C i),passed (C i)))
      (fun i => labels d (packets (C i)) (passed (C i))) T := by
    refine ⟨code F d,factor F d,fun i => ⟨rfl,?_⟩⟩
    obtain ⟨_,_,_,_,_,v⟩ := a i
    exact (decoded d v (p i)).2.trans
      (mul_le_mul_of_nonneg_left (b i).recover (Nat.cast_nonneg _))
  have y := (j.snd.fst.pair f).seq r
  obtain ⟨q,K,hq⟩ := decode_cost (F:=F)
  refine (j.fst.pair (f.pair y)).seq ⟨q,K,?_⟩
  intro i
  obtain ⟨m,w⟩ := hq (keys (C i))
    (passed (C i),labels d (packets (C i)) (passed (C i)))
  exact ⟨m,w.trans (mul_le_mul_of_nonneg_left (b i).unpack (Nat.cast_nonneg _))⟩

end NR15.Flag.Oracle

