import NR15.Tier.RaSignal
import NR15.Tier.MdRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

open NR15.Tier.Track NR15.Height

open Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {M : Mem (Front.Pile F)} {D : ℕ} {J : Type*} {T : J → ℝ}
open Segments Substitute Substitute.Pool

variable {a : Fin n} {h : Kit n u}


abbrev Deck (F : Type) := (ℕ × ℕ) × Mem Pointer × Recovery.Book F

def deck (x : Opaque F) : Deck F :=
  (((enumerate x.1.2.1 x.1.1.1).1+2*(ends x.1).1+1,x.1.1.1),(make x).2.2)

def page (d : Deck F) (j : ℕ) : Recovery.Labels.Name (Book F) :=
  (d.1,d.2.1 j,d.2.2)

structure Placed (h : Kit n u) (d : Deck F) : Prop where
  volume : d.1.1 = h.graph.volume
  width : d.1.2 = n
  book : d.2.2 = h.book
  initial : ∀ a : Fin n, slot u u.1.2.1 a = leafPtr a → d.2.1 a.val = leafPtr a
  past : ∀ (a : Fin n) (w : Fin u.1.2.1), slot u u.1.2.1 a = (true,w.val,0) →
    d.2.1 a.val = h.graph.ptr w

theorem placed (z : Plan n u) (g : Positive n u) (m : Uses n u.1.2 M)
    (s : ∀ t < u.1.2.1, Shaped n u t) :
    Placed (kit z g m s) (deck (skin u,M)) := by
  have p := (perfect z g m s).1
  refine ⟨?_,z.width,rfl,p.initial,p.past⟩
  change (enumerate u.2.1 u.1.1).1 + 2*(ends (skin u)).1 + 1 = _
  rw [shade_count,ends_skin,(kit z g m s).graph.size,z.width]
  rfl

structure Interval (κ : Archive F (Fin n)) (L : Set (Fin n)) (m t : ℕ) : Prop where
  valid : t ≤ κ.count
  places : ∀ i < κ.count, ∀ j, κ.zone i j → (i ∈ Ico m t ↔ j ∈ L)

structure Ticket (h : Kit n u) (d : Deck F) (w : Fin u.1.2.1) (L : Set (Fin n))
    (a : Fin n) (σ f : Fin n → ℤ) (Q : Tagged F (Fin n) (Fin n)) : Prop where
  area : (field n u w : Set (Fin n)) = L
  empty : Q ∅ 0 0 1 1
  issue : ∃ l : ℤ, Realizes (stretch f a l) σ (forget Q) (stars F a L) ∧
    ∀ (v : Mem F) b e, Recover.Query (stretch f a l) σ a L b e (atN n v) →
      Book.Double.Serves (page d a.val,v) (h.graph.side w) (Book.responseTo Q a v)

set_option maxHeartbeats 2200000 in
theorem read [NeZero n] {d₀ : Deck F} (q : ReadyLog n u root) (pl : Placed h d₀)
    (e : Fragment n u root c a σ f P A₀) (inside : a ∈ c.zone) :
    ∃ (m : ℕ) (w : Fin u.1.2.1) (S : FamilyOut F (Fin n)), NR15.Tier.Track.Sub S P ∧
      Ticket h d₀ w c.zone a σ f (physical c.zone A₀ S) ∧
      Interval (orderTag n u.1.2) c.zone m (w.val+1) ∧
      Total (orderTag n u.1.2) (payline u 0) m (w.val+1) c.zone A₀ S := by
  obtain ⟨t,l,r,ρ,π,k,y,z,w,pin,before,later⟩ := e.reaches
  obtain ⟨base,m,start⟩ := q.start
  subst root
  have gt := rising_valid k.kept.taped rfl
  have lt := lt_of_le_of_lt (Nat.le_add_right t c.nodes) gt
  obtain ⟨first,x⟩ := q.next t lt
  have prev : Away u 0 t c.zone := q.away (Nat.zero_le _) lt.le (fun i _ p => before i p)
  have after : Away u (t+c.nodes+1) u.1.2.1 c.zone :=
    q.away gt le_rfl (fun i a => later i a)
  have sr := Active.risen h start k y z x prev w e.odd rfl pin
  obtain ⟨S,sub,ticket,total⟩ := sr.served
  have flow := Flow.upper h.graph.h start k y z x prev w e.odd
  rw [Upper.nodes,← Nat.add_assoc] at flow
  have aligns : Matches u u.1.2.1 c.zone (stretch f a l) σ :=
    flow.aligned.after after h.graph.h
  have last := ticket.after after inside

  refine ⟨t,⟨t+c.nodes,gt⟩,S,sub,⟨(last.past _ rfl).2,last.zero,
    l,last.star _ _ aligns,?_⟩,⟨gt,?_⟩,total⟩
  · intro z b d ask
    have eq : Set.EqOn h.book d₀.2.2 (occupied u.1.2.1) := pl.book ▸ Set.eqOn_refl _ _
    have read := last.full eq _ _ aligns _ (pl.initial a) (pl.past a)
    unfold page
    rw [show d₀.1 = (h.graph.volume,n) from Prod.ext pl.volume pl.width]
    exact read z b d ask
  intro i valid j area
  have sp : (orderTag n u.1.2).Span t (t+c.nodes+1) c.zone := by
    have y := k.kept.taped.span
    rw [Upper.nodes,← Nat.add_assoc] at y
    exact y
  erw [mem_Ico]
  refine ⟨fun r => sp.inside i r.1 r.2 j area,fun u => ⟨?_,?_⟩⟩
  · exact le_of_not_gt (fun l => before _ l j u area)
  · exact lt_of_not_ge (fun l => later _ l valid j u area)

end NR53.Recovery.Mid.Fir.Fast
