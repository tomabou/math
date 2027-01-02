import NR15.Tier.QyTrial
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Kit n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}

open NR15.Tier.Track
variable {m : ℕ} {a₀ b₀ : Structure (Fin n)}


def Total (κ : Archive F (Fin n)) (π₀ : Fin n → ℤ) (m t : ℕ)
    (L : Set (Fin n)) (B : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (P : FamilyOut F (Fin n)) : Prop :=
  ∀ ⦃κ₁ β Δ c⦄, Regraded κ κ₁ β π₀ Δ → Touches κ₁ c Δ →
    ∀ ⦃w b x y⦄, P w b x y → Chose Δ L B x → y ≠ 0 →
      Cost κ₁ c m t ≤ 32*((marks L Δ).card:ℤ)

structure Signal (h : Kit n u) (m t : ℕ) (L : Set (Fin n)) (a : Fin n)
    (P : FamilyOut F (Fin n)) (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  valid : t < u.1.2.1
  served : ∃ S, NR15.Tier.Track.Sub S P ∧
    Strong h.graph h.book h.selectors (t+1) a L (physical L A₀ S) (some ⟨t,valid⟩) ∧
    Total (orderTag n u.1.2) (payline u 0) m (t+1) L A₀ S

namespace Active
set_option maxHeartbeats 1650000 in
theorem signal [NeZero n] (u₀ : Active h m t α.full f σ P A₀)
    (start : Layout u 0 base)
    (b : Upper.Build r α ρ π f σ P A₀)
    (e : α.FitsLeaves π σ)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (allow : Allowed f σ a v) (legal : Legal f σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.full.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (range : r = true → ∀ i, v i ≠ 0 → f i - f a < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch f a m) σ (installed P f A a v) (stars F a α.zone))
    (entry : (orderTag n u.1.2).Known t α.zone π f σ l a v (A₀.trans (liftAt A a v hv)))
    (data : recall base.pin u.1.2 (color u) u.2.2.2.2 t α.zone A) :
    Signal h m t α.zone a (installed P f A a v) (A₀.trans (liftAt A a v hv)) := by
  obtain ⟨S,j,q,s₀⟩ := u₀.kept
  have j₀ := j.install f A a v
  have m₀ : Fold u t α.zone a := ⟨held,entry.pin,entry.area⟩
  have g : Rising u t α.zone S a base.pin f σ v A l := by
    refine ⟨m₀,entry.valid,q.aligned,entry.time,entry.row,data,?_,?_,
      legal,off,allow,small,o,pos,j₀.realize (all _ pos)⟩
    · intro i d j z g
      exact q.stable _ d _ z (by rw [start.labels,start.labels,g])
    · exact fun _ d _ z eq => cross _ _ (q.together _ d _ z eq)
  have b₀ : Upper.Build r (.rise l α) ρ π (stretch f a l) σ
      (installed P f A a v) (A₀.trans (liftAt A a v hv)) :=
    .raise b pos held allow legal off small range all
  obtain ⟨part,Θ,d,c⟩ := q.packed.context
  have read := c.toContext.supply g (j.valid b.good) hv
  let w : Fin u.1.2.1 := ⟨t,entry.valid⟩
  have past (i : Fin u.1.2.1) (z : some w = some i) :
      i.val < t+1 ∧ (field n u i : Set (Fin n)) = α.zone := by
    obtain rfl := Option.some.inj z
    exact ⟨Nat.lt_succ_self t,Set.ext (fun k => in_field.trans (m₀.area k))⟩
  have service := marked_clerk (α₀:=.rise l α) (q:=h.graph) b₀ j₀ (fun _ v => (y _ v).1)
    (g.prices h.graph.h) (all _ pos) past read
  have old := Port.capture (w:=w) c g (j.valid b.good) hv h.saved service
  have r₀ := narrow (A₀.trans (liftAt A a v hv)) α.zone (installed S f A a v)
  have next := old.shrink r₀ (marked_clerk (α₀:=.rise l α) (q:=h.graph) b₀ j₀.prune
    (fun _ v => (y _ v).1) (g.prices h.graph.h) (all _ pos) past (shrink_clerk r₀ read))
  have rated := s₀.lift j b (fun _ v => (y _ v).1) u₀.span u₀.lower hv entry

    allow legal o pos (all _ pos)
  refine ⟨entry.valid,_,j₀.prune,next,?_⟩
  intro τ r Δ cut rev hit w b' x y ev chosen nz
  have v₁ := rated rev hit (NR15.Tier.Track.top rev u₀.span entry cut) ev chosen
  have v₂ := v₁.finish (b₀.good.sound.bound (j₀.prune.sub ev)).1 nz
  by_cases c : (marks α.zone Δ).card = 0
  · rw [(v₁.empty c).2.1,c];simp
  omega

set_option maxHeartbeats 1200000 in
theorem risen [NeZero n] (h : Kit n u) (start : Layout u 0 base)
    (e : Upper.Routed (orderTag n u.1.2) (recall base.pin u.1.2 (color u) u.2.2.2.2)
      r t α ρ π f σ P A₀)
    (labels : Refill.Labels base.pin ρ α) (fit : α.FitsLeaves π σ)
    (q : Layout u t part) (m : Away u 0 t α.zone)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1)
    (shape : α = .rise l β) (pin : pivot u (t+β.nodes) = a.val) :
    Signal h t (t+β.nodes) α.zone a P A₀ := by
  induction e generalizing part with
  | real | cut | merge => cases shape
  | @raise t γ ρ π f σ P B l j v hv A g pos held allow legal off cross small range all entry data ih =>
    cases shape
    have eq : a = j := Fin.ext (pin.symm.trans entry.pin)
    subst j
    have z := upper h start g labels fit q m y o entry.valid.le
    exact z.signal start g.kept.taped.built fit y o pos held allow legal off cross small range all entry data
  | adjust _ z g ih =>
    exact ih (labels.congr (fun _ y => (g _ y).2.2.2.symm))
      (fit.congr (fun _ v => ⟨(g _ v).1.symm,(g _ v).2.2.1.symm⟩)) q m
      (River.restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2.1⟩)) z shape pin

end Active
end NR53.Recovery.Mid.Fir.Fast
