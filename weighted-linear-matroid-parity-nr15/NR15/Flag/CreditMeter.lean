import NR15.Flag.DockCollect
import NR15.Flag.BayCharge
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Receipt
open Pulse
variable (a : Receipt e q) {B : Finset (Fin m)}
def face (t : ℕ) := Chamber.face (a.X t)
def marks (B : Finset (Fin m)) (t : ℕ) := Face.support x e.job e.f B (a.face t)
def events := Lace.events (Station.Stroke.entry ∘ a.D)
theorem safe (h : i < e.len q) :
    Face.Safe x e.V e.job e.f (a.face i) (a.face (i+1)) (a.events i) := by
  obtain ⟨q₀,d,t⟩ := exists_beat (show i < Ridge.finish e.p q from h)
  obtain ⟨_,_,_,r,eq,_⟩ := a.done.log.saved i h _ _ t
  unfold face;rw [eq];exact r.stroke

theorem marked (B : Finset (Fin m)) (h : Ridge.under e.p q r) :
    a.marks B (Ridge.finish e.p r) =
      Ridge.share e.p (fun j => e.job.fst (e.f j)) B r := by
  have g := end_beat h
  obtain ⟨_,_,w⟩ := a.done.record_at g.bound g
  rw [Nat.sub_add_cancel (positive e.p r)] at w
  simp only [marks,face,Chamber.face,Face.support,Retire.portion,w.axis,
    w.level,Ramp.Rim.last_lev e.p r,Ridge.share,Fold.Body,Set.mem_toFinset]

theorem nested (B : Finset (Fin m)) (l : i ≤ j) (t : j ≤ e.len q) : a.marks B i ⊆ a.marks B j := by
  induction l with
  | refl => exact Subset.rfl
  | @step j l ih => exact (ih (by omega)).trans ((a.safe t).nested B)

theorem journey (m : Face.Awake x e.V e.job e.f B) (l : i ≤ j)
    (t : j ≤ e.len q) (k : (a.marks B i).Nonempty) :
    ∃ u v, Face.spot x e.V e.job e.f B (a.face j) v ∧
      Journey a.events i u j v (#(a.marks B j)-#(a.marks B i)) := by
  induction l with
  | refl =>
    obtain ⟨u,s⟩ := Face.present m (a.face i) k
    rw [Nat.sub_self];exact ⟨u,u,s,.nil⟩
  | @step j l ih =>
    obtain ⟨u,v,s,g⟩ := ih (by omega)
    have h := a.safe t
    have w := a.nested B l (by omega)
    have z : a.marks B j ⊆ a.marks B (j+1) := h.nested B
    have n := k.mono w
    obtain ⟨y,o⟩ := Face.present m (a.face (j+1)) (n.mono z)
    have c := g.cons (h.active B n _ _ s o)
    have t₀ := card_le_card w
    have t₁ := card_le_card z
    rw [show #(a.marks B (j+1)) - #(a.marks B i) =
      (#(a.marks B j)-#(a.marks B i))+(#(a.marks B (j+1))-#(a.marks B j)) by omega]
    exact ⟨_,_,o,c⟩
end Receipt
namespace Ledger
open Pulse
variable (D : Ledger e v) {B : Finset (Fin m)}
theorem allows (w : Face.Awake x e.V e.job e.f B) (evt : Log) (K R h : ℕ) :
    Meter.Allows e.p D.meter evt (fun j => e.job.fst (e.f j)) B K R h := by
  intro q r
  refine ⟨regular e.p q,?_⟩
  intro i _ y h
  let a := D.book q r
  have b := Nat.le_of_lt_succ y
  have g := (regular e.p q).mono (Nat.succ_le_succ b) le_rfl
  have l : (a.marks B (time e.p q (i+1))).Nonempty := by
    rw [← finish_at b,a.marked _ (Ridge.current b).1]
    exact card_pos.mp h
  obtain ⟨_,_,_,k⟩ := a.journey w g le_rfl l
  obtain ⟨s,u,l⟩ := k.certificate
  rw [D.law r]
  refine ⟨s,u,?_⟩
  change Debt.use (time e.p q (i+1)) (Ridge.finish e.p q-time e.p q (i+1)) s ≤ _
  change Debt.use (time e.p q (i+1)) (Ridge.finish e.p q-time e.p q (i+1)) s = _ at l
  rw [l]
  change #(a.marks B (Ridge.finish e.p q)) - _ ≤ _
  rw [a.marked _ (.self _ _),amount,Nat.add_sub_cancel,cell_here (.self _ _)]
  exact Nat.sub_le _ _
end Ledger

namespace Change
theorem paired_meter (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂) (D' : Ledger e v)
    (h : ∀ q r, g.Echo D q (D'.book q r)) :
    Meter.Matches e₂.p e.p D.meter D'.meter evt α := by
  refine ⟨fun q r s t m => lifted_time e₂.p e.p e₂.env.inc g.kept s t m,?_⟩
  intro q r s t m
  change Debt.Map _ _ 0 0 (time e₂.p q (Ridge.cut e₂.p evt q))
  rw [D.law s,D'.law t,lifted_time e₂.p e.p e₂.env.inc g.kept s t m]
  exact (h _ t _ s m).pulse
end Change
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Credit
variable {B : ℕ}
def scalar (S B : ℕ) := 2*S*B
def scale (S B : ℕ) := 20*S*S*(scalar S B+108)
def unit (δ : ℝ) (S h L B : ℕ) := Replay.fee δ (S*h) L (scale S B)
def factor (δ : ℝ) (S h L B : ℕ) :=
  (4*(((logFactor (S*h)+1:ℕ):ℝ)+1) + 1)*unit δ S h L B

variable (e : Scene F N m x)
def mass (q : Slot x) := Ridge.load e.K e.R e.p q
def debt (a : Receipt e q) (i : ℕ) :=
  Debt.value (Ramp.law a.D) (mass e q) (e.K*e.h) i (e.len q-i)
def budget (a : Receipt e q) (i : ℕ) := mass e q + debt e a i

theorem pos (q : Slot x) : 0 < mass e q := by
  have h : 0 < globalPrice e.K e.R e.p q := by
    exact (Nat.mul_pos ((rows_pos e.p q false).trans_le
      (local_width e.env.means.dims e.env.means.dark e.p q false))
        (rows_pos e.p q true)).trans_le (Nat.le_add_right _ _)
  have v := global_le e.K e.R e.p q
  unfold mass;omega

theorem wide (q : Slot x) (u : e.h^2 ≤ B*e.R) :
    e.h*Ridge.rows e.p q false*(e.len q+1) ≤ scalar e.S B*mass e q := by
  have r := e.env.height q
  have h : e.len q+1 ≤ e.S*e.h := by unfold Scene.len;omega
  have m : e.R*Ridge.rows e.p q false ≤ 2*mass e q :=
    (Nat.le_add_left _ _).trans (global_le e.K e.R e.p q)
  calc
    _ ≤ e.h*Ridge.rows e.p q false*(e.S*e.h) := Nat.mul_le_mul_left _ h
    _ = e.S*(e.h^2*Ridge.rows e.p q false) := by ring
    _ ≤ e.S*(B*e.R*Ridge.rows e.p q false) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u)
    _ = e.S*B*(e.R*Ridge.rows e.p q false) := by ring
    _ ≤ e.S*B*(2*mass e q) := Nat.mul_le_mul_left _ m
    _ = _ := by unfold scalar;ring

theorem fixed (q : Slot x) (u : e.h^2 ≤ B*e.R) :
    e.fee q ≤ scale e.S B*mass e q := by
  have a := (Nat.le_mul_of_pos_right _ (Nat.succ_pos (e.len q))).trans (wide e q u)
  have l : globalPrice e.K e.R e.p q ≤ 2*mass e q := global_le ..
  rw [Scene.fee,Liner.rate,scale,← Nat.mul_assoc 20,Nat.mul_assoc _ _ (mass _ _)]
  apply Nat.mul_le_mul
  · exact Nat.le_mul_of_pos_right _ e.env.means.scale.pos
  rw [Nat.add_mul];omega

theorem bound {a : Receipt e q} (u : e.h^2 ≤ B*e.R) (i : ℕ) (w : i ≤ e.len q) :
    Ramp.Public.volume e.K e.R e.h e.S e.p q (Ramp.law a.D) i (e.len q-i) ≤
      scale e.S B*budget e a i ∧
    4*e.S*e.S*Ramp.units e.K e.R e.h e.p q (Ramp.law a.D) i (e.len q-i) ≤
      scale e.S B*budget e a i ∧
    (4*e.S*e.S*(e.h*Ridge.rows e.p q false*i+2*Ramp.area e.K e.R e.p q 0 i)) ≤
      scale e.S B*budget e a i := by
  have f : i+(e.len q-i) ≤ Ridge.finish e.p q := (Nat.add_sub_of_le w).le
  have h := wide e q u
  have g : globalPrice e.K e.R e.p q ≤ 2*mass e q := global_le ..
  have r : Debt.value (Ramp.law a.D) (globalPrice e.K e.R e.p q) (e.K*e.h) i
      (e.len q-i) ≤ 2*debt e a i := (Debt.optimal ..).scaled g (by decide)
  have t := (Nat.mul_le_mul_left (e.h*Ridge.rows e.p q false)
    (show e.len q-i ≤ e.len q+1 by omega)).trans h
  have t₁ := (Nat.mul_le_mul_left (e.h*Ridge.rows e.p q false)
    (show i ≤ e.len q+1 by omega)).trans h
  have t₂ := (Nat.mul_le_mul (Nat.le_mul_of_pos_left (Ridge.rows e.p q false) e.env.means.depth)
    (show e.len q-i+1 ≤ e.len q+1 by omega)).trans h
  have v : Ramp.area e.K e.R e.p q i (e.len q-i) ≤ 36*mass e q := Ramp.area_le f
  have v' : Ramp.area e.K e.R e.p q 0 i ≤ 36*mass e q := Ramp.area_le (by rw [zero_add];exact w)
  have w₁ : Ramp.account e.K e.R e.h e.p q (Ramp.law a.D) i (e.len q-i) ≤
      36*debt e a i := Ramp.account_le f
  rw [scale,Nat.mul_assoc _ _ (budget _ _ _),budget,
    Nat.add_mul (scalar e.S B),Nat.mul_add (scalar e.S B),
    Ramp.Public.volume,Cloth.bill,Cloth.factor,Ramp.units]
  refine ⟨Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) ?_,
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) ?_,
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) ?_⟩ <;> omega
end Credit
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Credit
variable (e : Scene F N m x) {B : ℕ}
theorem amp (B : ℕ) : 1 ≤ unit e.δ e.S e.h e.L B := by
  rw [← Nat.cast_one (R:=ℝ)]
  apply Replay.fee_ge e.env.means.power e.env.means.top e.env.means.len
  have := e.env.means.scale.pos
  unfold scale
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) this) this)
    (Nat.add_pos_right _ (by decide))

theorem boost (B : ℕ) : 1 ≤ factor e.δ e.S e.h e.L B := by
  unfold factor
  refine one_le_mul_of_one_le_of_one_le ?_ (amp e B)
  have := Nat.cast_nonneg (α:=ℝ) (logFactor (e.S*e.h)+1)
  linarith

theorem pay {a : Receipt e q} (u : e.h^2 ≤ B*e.R) {i : ℕ} (w : i ≤ e.len q) :
    a.charge i ≤ factor e.δ e.S e.h e.L B * (budget e a i:ℝ) := by
  obtain ⟨r,g,l⟩ := bound e (a:=a) u i w
  let U := unit e.δ e.S e.h e.L B * (budget e a i:ℝ)
  let H := 4*(((logFactor (e.S*e.h)+1:ℕ):ℝ)+1)
  have h : 1 ≤ H := by
    unfold H; have := Nat.cast_nonneg (α:=ℝ) (logFactor (e.S*e.h)+1); linarith
  have t : 1 ≤ U := one_le_mul_of_one_le_of_one_le (amp e B)
    (Nat.one_le_cast.mpr ((pos e q).trans_le (Nat.le_add_right _ _)))
  have eq : factor e.δ e.S e.h e.L B * (budget e a i:ℝ) = H*U+U := by
    rw [factor,mul_assoc,add_mul,one_mul]
  have pay (n : ℕ) (b : n ≤ scale e.S B*budget e a i) :
      Replay.fee e.δ (e.S*e.h) e.L n ≤ U := by
    unfold U unit Replay.fee
    rw [mul_assoc,← Nat.cast_mul, Nat.mul_assoc 64]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ b))
      (zero_le_one.trans (Replay.factor_ge e.env.means.power e.env.means.top e.env.means.len))
  have p₀ : (e.fee q:ℝ) ≤ U :=
    (Replay.fee_ge e.env.means.power e.env.means.top e.env.means.len le_rfl).trans
      (pay _ ((fixed e q u).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))))
  have p₁ : a.fare i ≤ U := pay _ r
  have p₂ := pay _ l
  have p₃ := pay _ g
  have h' := le_mul_of_one_le_left (zero_le_one.trans t) h
  have h₀ : U ≤ H*U+U := le_add_of_nonneg_left ((zero_le_one.trans t).trans h')
  rw [eq,Receipt.charge,Receipt.cost,Scene.price,Scene.tally,Warm.tally,Ramp.price,Ramp.cash]
  exact max_le (max_le (max_le (p₀.trans h₀) (add_le_add (p₂.trans h') t))
    (by rw [add_comm];exact add_le_add (mul_le_mul_of_nonneg_left p₃
      (zero_le_one.trans h)) t)) (max_le (p₀.trans h₀) (p₁.trans h₀))
end Credit
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Credit
def service (K R : ℕ) := 21*K*R+1+(2*logFactor K+1)*(3*K*R)
theorem service_pos (K R : ℕ) : 0 < service K R := by unfold service;omega
variable (e : Scene F N m x)
theorem capacity (p : 0 < e.K) :
    e.duration+1+(∑ q ∈ roots e.p, mass e q) ≤ service e.K e.R := by
  apply Nat.add_le_add _ (Meter.load_outer e.fit.dim e.fit.size e.p)
  apply Nat.add_le_add_right
  have h : Zone.step e.K ≤ 3*e.K := by unfold Zone.step;omega
  refine (Nat.mul_le_mul h e.fit.slots).trans_eq ?_
  ring
end Credit

namespace Ledger
variable (D : Ledger e v) {B : ℕ}
def asset := D.meter.asset e.K e.R e.h
def spent (b : Slot x → ℕ) := D.meter.spent e.K e.R e.h b
def budget (B : ℕ) (b : Slot x → ℕ) :=
  Credit.factor e.δ e.S e.h e.L B * ((Credit.service e.K e.R + D.spent b : ℕ):ℝ)

theorem one (B : ℕ) (b : Slot x → ℕ) : 1 ≤ D.budget B b :=
  one_le_mul_of_one_le_of_one_le (Credit.boost e B) (Nat.one_le_cast.mpr
    ((Credit.service_pos _ _).trans_le (Nat.le_add_right _ _)))

theorem limit {b : Slot x → ℕ} (p : 0 < e.K) (u : e.h^2 ≤ B*e.R)
    (l : ∀ q, b q ≤ Ridge.pos e.p q+1)
    (g : Slot x → ℝ) (h : ∀ q, root e.p q → g q ≤ D.write b q) :
    e.bill g e.duration + 1 ≤ D.budget B b := by
  let f := Credit.factor e.δ e.S e.h e.L B
  let a := D.meter.last e.K e.R e.h b
  have v : 1 ≤ f := Credit.boost e B
  have d : 0 ≤ f := zero_le_one.trans v
  have r : ∑ q ∈ roots e.p, g q ≤
      ∑ q ∈ roots e.p, f*((Credit.mass e q + a q:ℕ):ℝ) := by
    refine sum_le_sum fun q t => ?_
    have w := root_iff.mp t
    have y := (regular e.p q).mono (l q) le_rfl
    have x := (h q w).trans_eq (D.account w b).1
    refine (x.trans (Credit.pay e u y)).trans_eq ?_
    dsimp only [a,Credit.budget,Credit.debt,Meter.last,Meter.costs]
    rw [D.law w];rfl
  rw [← mul_sum,← Nat.cast_sum,sum_add_distrib] at r
  have c : e.duration + 1 + ((∑ q ∈ roots e.p, Credit.mass e q) + D.spent b) ≤
      Credit.service e.K e.R + D.spent b := by
    rw [← add_assoc]
    exact Nat.add_le_add_right (Credit.capacity e p) _
  rw [e.total,budget]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) d)
  rw [Nat.cast_add,mul_add,Nat.cast_add,Nat.cast_one,add_right_comm]
  exact add_le_add (le_mul_of_one_le_left (by positivity) v) r

theorem writing {b : Slot x → ℕ} (p : 0 < e.K) (u : e.h^2 ≤ B*e.R)
    (l : ∀ q, b q ≤ Ridge.pos e.p q+1) :
    e.bill (D.write b) e.duration + 1 ≤ D.budget B b :=
  D.limit p u l _ (fun _ _ => le_rfl)

theorem erasing {b : Slot x → ℕ} (p : 0 < e.K) (u : e.h^2 ≤ B*e.R)
    (l : ∀ q, b q ≤ Ridge.pos e.p q+1) :
    e.bill (D.refund b) e.duration + 1 ≤ D.budget B b :=
  D.limit p u l _ (fun q r => by
    rw [(D.account r b).1,(D.account r b).2]
    exact le_max_right ..)
end Ledger
end NR15.Flag.Aux.Vessel.Win
