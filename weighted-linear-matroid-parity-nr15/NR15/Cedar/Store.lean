import NR15.Cedar.Compare
import NR15.Cedar.Narrow
import NR15.Cedar.Walk
import NR53.RestitchResumed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y y' : Refill.File F} {pack : Package F}

theorem original (h : Branched.Full A w L J S l (z,x,v) d₀) (a : z.1.1.1.1.1 = n) :
    Cedar.Legal n (initialArchive z) := by
  obtain ⟨m,τ,C,s,f,_,_,b⟩ := h.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,g⟩ := h.ready
  have e : N = m := g.length.symm.trans f.filed.length
  subst N
  rw [← a,f.filed.length]
  have t : Quotes.Exact z.1.1.1.1.1 (Branched.start z 0) x.2 := h.split
  rw [f.filed.length] at t
  obtain ⟨α,c,_⟩ := f.archive g b t
  obtain ⟨_,_,_,d,_⟩ := c.stored
  exact legal d c.length

structure Certified (n : ℕ) (y : Refill.File F) : Prop where
  sorted : Sorted n y.tape
  legal : Cedar.Legal n y.tape
  rated : ∀ [NeZero n], Vote.Rated y n

theorem Certified.copy (d : Certified n y) (w : y'.tape = y.tape)
    (g : y'.table = y.table) : Certified n y' := by
  refine ⟨w.symm ▸ d.sorted,w.symm ▸ d.legal,?_⟩
  intro
  exact (copy_twin d.sorted d.legal w g).rated d.rated

theorem fresh_bound (t : Rebuilt A w L J S l pack) [NeZero m] (e : pack.1.width = m) :
    ∀ k < pack.1.count, Narrow pack.1 m k := by
  obtain ⟨d,τ,β,p,Q,B,H,b⟩ := t
  have j : d = m := b.size.symm.trans e
  subst d
  intro k h
  exact bounded b.order.kept.taped (by intro i w;omega) (fun _ _ => rfl) rfl (Nat.zero_le _)
    (by rw [Nat.zero_add,← b.count]; exact h)

theorem archive (a : Branched.Full A w L J S l (surface y v c) d₀)
    (b : Rounds.Summed (depot y v c)) (d : Certified y.width y)
    (g : ∀ {m : ℕ} [inst : NeZero m], y.width = m → ∀ k < y.count, Narrow y m k) :
    Canonical (depot y v c) := by
  intro n hz w₀
  change y.width = n at w₀
  rw [w₀] at d
  have u : Rapid.Good n (unroll (depot y v c)) := by
    rw [← w₀]
    exact a.reader_ready b
  let y' := proxy y.table (initialArchive (depot y v c))
  have s : Sorted n y'.tape := collected u.size
  have t : Cedar.Legal n y'.tape := original a w₀
  have v' : Agree n y.tape y'.tape y.count y'.count :=
    fun i => (played w₀ i).symm.trans (extracted u i).symm
  have q : Quotes.Exact y.width (Branched.start (depot y v c) 0) y.table.2 := a.split
  rw [w₀] at q
  have t₀ := twin d.sorted d.legal s t v' (fun _ => rfl)
  refine ⟨y',rfl,q,t₀.rated d.rated,?_⟩
  intro k h
  have a₀ := h.trans_eq t₀.count.symm
  exact t₀.narrow a₀ (g w₀ _ a₀)


end NR15.Cedar

