import NR15.Tier.KiRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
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
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}
namespace Flow

variable {a₀ b₀ : Structure (Fin n)}

variable (h : Plan n u) (start : Layout u 0 base)
include h start

set_option maxHeartbeats 1100000 in
theorem real_prefix [NeZero n]
    (e : Spin.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t a₀ π f σ P A₀)
    (labels : a₀.Pairs (Refill.localName base.pin)) (fit : a₀.EvenFees π)
    (q : Layout u t part) (m : Away u 0 t a₀.zone)
    (y : Matches u 0 a₀.zone π σ) (o : ∀ i, σ i % 2 = 1)
    (d : t ≤ p) (w : p < t+a₀.nodes) : ∃ step : Rescan.Period.Partition n, Layout u p step := by
  induction e generalizing part with
  | void => simp [Structure.nodes] at w;omega
  | pair => simp [Structure.nodes] at w;omega
  | @merge t α β π f σ P R A B a b z ih jh =>
    rw [Structure.nodes,← Nat.add_assoc] at w
    by_cases z₀ : p < t+α.nodes
    · exact ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
        (y.restrict Set.subset_union_left) o d z₀
    have left := real h start a labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o
    obtain ⟨_,k⟩ := left.packed.layout
    exact jh labels.2 fit.2 k ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o (le_of_not_gt z₀) w
  | @raise t α π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    rw [Structure.nodes,← Nat.add_assoc] at w
    by_cases z₀ : p < t+α.nodes
    · exact ih labels fit q m y o d z₀
    have eq : p = t+α.nodes := by omega
    rw [eq]
    exact (real h start a labels fit q m y o).packed.layout
  | adjust _ z g ih =>
    exact ih labels (Structure.EvenFees.congr fit (fun _ v => (g _ v).1.symm))
      q m (restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2⟩)) z
      d w

set_option maxHeartbeats 1100000 in
theorem upper_prefix [NeZero n]
    (e : Upper.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t α ρ π f σ P A₀)
    (labels : Refill.Labels base.pin ρ α) (fit : α.FitsLeaves π σ)
    (q : Layout u t part) (m : Away u 0 t α.zone)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1)
    (d : t ≤ p) (w : p < t+α.nodes) : ∃ step : Rescan.Period.Partition n, Layout u p step := by
  induction e generalizing part with
  | real a => exact real_prefix (h:=h) start a labels fit q m y o d w
  | cut => simp [Upper.nodes] at w;omega
  | @merge t α β ρ π f σ P R A B a b z ih jh =>
    rw [Upper.nodes,← Nat.add_assoc] at w
    by_cases z₀ : p < t+α.nodes
    · exact ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
        (y.restrict Set.subset_union_left) o d z₀
    have left := upper h start a labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o
    obtain ⟨_,k⟩ := left.packed.layout
    exact jh labels.2 fit.2 k ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o (le_of_not_gt z₀) w
  | @raise t α ρ π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    rw [Upper.nodes,← Nat.add_assoc] at w
    by_cases z₀ : p < t+α.nodes
    · exact ih labels fit q m y o d z₀
    have eq : p = t+α.nodes := by omega
    rw [eq]
    exact (upper h start a labels fit q m y o).packed.layout
  | adjust _ z g ih =>
    exact ih (labels.congr (fun _ y => (g _ y).2.2.2.symm))
      (fit.congr (fun _ v => ⟨(g _ v).1.symm,(g _ v).2.2.1.symm⟩)) q m
      (restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2.1⟩)) z
      d w

end Flow
end NR53.Recovery.Mid.Fir

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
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
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}
namespace Flow


set_option maxHeartbeats 1200000 in
theorem observe [NeZero n] (q : Flow h t α.full f σ P A₀)
    (start : Layout u 0 base)
    (b : Upper.Build r α ρ π f σ P A₀)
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
    ∃ gt : t < u.1.2.1, Clerk h (t+1) a α.zone
      (physical α.zone (A₀.trans (liftAt A a v hv)) (installed P f A a v))
      (some ⟨t,gt⟩) := by
  have m : Fold u t α.zone a := ⟨held,entry.pin,entry.area⟩
  have g : Rising u t α.zone P a base.pin f σ v A l := by
    refine ⟨m,entry.valid,q.aligned,entry.time,entry.row,data,?_,?_,
      legal,off,allow,small,o,pos,all _ pos⟩
    · intro i d j z g
      exact q.stable _ d _ z (by rw [start.labels,start.labels,g])
    · exact fun _ d _ z eq => cross _ _ (q.together _ d _ z eq)
  have b₀ : Upper.Build r (.rise l α) ρ π (stretch f a l) σ
      (installed P f A a v) (A₀.trans (liftAt A a v hv)) :=
    .raise b pos held allow legal off small range all
  obtain ⟨part,Θ,d,c⟩ := q.packed.context
  have read := c.supply g b.good hv
  have service := clerk b₀ (fun _ v => (y _ v).1) (g.prices h) g.real
    (fun i z => by
      obtain rfl := Option.some.inj z
      refine ⟨Nat.lt_succ_self t,?_⟩
      ext k
      exact in_field.trans (m.area k)) read
  exact ⟨g.valid,service⟩

set_option maxHeartbeats 1200000 in
theorem risen [NeZero n] (h : Plan n u) (start : Layout u 0 base)
    (e : Upper.Routed (orderTag n u.1.2) (recall base.pin u.1.2 (color u) u.2.2.2.2)
      r t α ρ π f σ P A₀)
    (labels : Refill.Labels base.pin ρ α) (fit : α.FitsLeaves π σ)
    (q : Layout u t part) (m : Away u 0 t α.zone)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1)
    (shape : α = .rise l β) (pin : pivot u (t+β.nodes) = a.val) :
    ∃ gt : t+β.nodes < u.1.2.1,
      Clerk h (t+β.nodes+1) a α.zone (physical α.zone A₀ P) (some ⟨t+β.nodes,gt⟩) := by
  induction e generalizing part with
  | real | cut | merge => cases shape
  | @raise t γ ρ π f σ P B l j v hv A g pos held allow legal off cross small range all entry data ih =>
    cases shape
    have eq : a = j := Fin.ext (pin.symm.trans entry.pin)
    subst j
    have z := upper h start g labels fit q m y o
    exact z.observe start g.kept.taped.built y o pos held allow legal off cross small range all entry data
  | adjust _ z g ih =>
    exact ih (labels.congr (fun _ y => (g _ y).2.2.2.symm))
      (fit.congr (fun _ v => ⟨(g _ v).1.symm,(g _ v).2.2.1.symm⟩)) q m
      (restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2.1⟩)) z shape pin

end Flow
end NR53.Recovery.Mid.Fir

