import NR15.Tier.YwEcho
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



variable {R₀ : Set (Fin n) → Prop}

structure Anchored (n : ℕ) (R₀ : Set (Fin n) → Prop) (u : Supply F) (root : Fin n → Fin n)
    (c : Upper (Fin n)) (a : Fin n) (σ f : Fin n → ℤ)
    (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  odd : ∀ i, σ i % 2 = 1
  reaches : ∃ (t : ℕ) (l : ℤ) (r : Bool) (ρ : Fin n → Fin n) (π : Fin n → ℤ)
      (P₁ : FamilyOut F (Fin n)) (A₁ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
      (A : Form F (Fin n → F)) (v : Fin n → F) (hv : v a = 1),
    Upper.Routed (orderTag n u.1.2) (recall root u.1.2 (color u) u.2.2.2.2)
      r t c ρ π f σ P₁ A₁ ∧
    0 < l ∧ a ∈ c.zone ∧ Allowed f σ a v ∧ Legal f σ A ∧
    (∀ i ∉ c.zone, A.val (axis F i) = 0) ∧
    (∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0) ∧
    (∀ i ∉ c.zone, v i = 0) ∧
    (r = true → ∀ i, v i ≠ 0 → f i - f a < 2*l) ∧
    (∀ m : ℤ, 0 < m → Realizes (stretch f a m) σ (installed P₁ f A a v) (stars F a c.zone)) ∧
    (orderTag n u.1.2).Known (t+c.nodes) c.zone π f σ l a v (A₁.trans (liftAt A a v hv)) ∧
    recall root u.1.2 (color u) u.2.2.2.2 (t+c.nodes) c.zone A ∧
    P = installed P₁ f A a v ∧ A₀ = A₁.trans (liftAt A a v hv) ∧
    Refill.Labels root ρ c ∧ c.FitsLeaves π σ ∧ Matches u 0 c.zone π σ ∧
    (∀ k < t, ∀ i ∈ c.zone, ¬ (orderTag n u.1.2).zone k i) ∧
    (∀ k, t+c.nodes < k → k < u.1.2.1 → ∀ i ∈ c.zone,
      ¬ (orderTag n u.1.2).zone k i) ∧
    ∀ Δ, Upper.Kept (Echoing Δ (orderTag n u.1.2).Known) r t c ρ π f σ P₁ A₁ → R₀ Δ
set_option maxHeartbeats 2200000 in
theorem readEcho [NeZero n] {d₀ : Deck F} (q : ReadyLog n u root) (pl : Placed h d₀)
    (e : Anchored n R₀ u root c a σ f P A₀) (inside : a ∈ c.zone) :
    ∃ (m : ℕ) (w : Fin u.1.2.1) (S : FamilyOut F (Fin n)), NR15.Tier.Track.Sub S P ∧
      Ticket h d₀ w c.zone a σ f (physical c.zone A₀ S) ∧
      Interval (orderTag n u.1.2) c.zone m (w.val+1) ∧
      Total (orderTag n u.1.2) (payline u 0) m (w.val+1) c.zone A₀ S ∧
      ∀ ⦃Δ w b x y⦄, S w b x y → Chose Δ c.zone A₀ x → R₀ Δ := by
  obtain ⟨t,l,r,ρ,π,P₁,A₁,A,v,hv,child,pos,held,allow,legal,off,cross,
    small,range,all,entry,data,rfl,rfl,y,z,w,before,later,finish⟩ := e.reaches
  obtain ⟨base,m,start⟩ := q.start
  subst root
  have k : Upper.Routed (orderTag n u.1.2) (recall base.pin u.1.2 (color u) u.2.2.2.2)
      r t (.rise l c) ρ π (stretch f a l) σ (installed P₁ f A a v) (A₁.trans (liftAt A a v hv)) :=
    .raise child pos held allow legal off cross small range all entry data
  have gt := entry.valid
  have lt := lt_of_le_of_lt (Nat.le_add_right t c.nodes) gt
  obtain ⟨first,x⟩ := q.next t lt
  have prev : Away u 0 t c.zone := q.away (Nat.zero_le _) lt.le (fun i _ p => before i p)
  have after : Away u (t+c.nodes+1) u.1.2.1 c.zone :=
    q.away gt le_rfl (fun i a => later i a)
  have guarded := Guarded.upper h start child y z x prev w e.odd gt.le
  have sr := guarded.signal start child.kept.taped.built z w e.odd pos held allow legal off cross
    small range all entry data
  obtain ⟨S,sub,ticket,total,kept⟩ := sr.served
  have flow := Flow.upper h.graph.h start k y z x prev w e.odd
  rw [Upper.nodes,← Nat.add_assoc] at flow
  have aligns : Matches u u.1.2.1 c.zone (stretch f a l) σ :=
    flow.aligned.after after h.graph.h
  have last := ticket.after after inside

  refine ⟨t,⟨t+c.nodes,gt⟩,S,sub,⟨(last.past _ rfl).2,last.zero,
    l,last.star _ _ aligns,?_⟩,⟨gt,?_⟩,total,fun {_ _ _ _ _} g m => finish _ (kept g m)⟩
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

