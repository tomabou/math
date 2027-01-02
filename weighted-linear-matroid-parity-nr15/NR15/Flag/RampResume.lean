import NR15.Flag.RampTransfer
/-! The join after a retained prefix uses a supplied cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)

namespace Resume
variable {A₀ : Type} {a₁' : Rack.ListAt} {c : Bool}
    {ι : Type} {w : ι → ℝ} {d : ℝ}

abbrev Book (F : Type) := Tape F × Mix.Shelf × Mix.Shelf
abbrev Index := Rack.ListAt × ℕ × ℕ
abbrev Request (F : Type) := (ℕ × ℕ × ℕ × Grid F) × Index × Book F

def right (a : Request F) : Rack.Span :=
  (a.2.1.1,a.1.1+a.1.2.1,a.1.2.2.1)
def left (a : Request F) :=
  query a.2.2.1 a.2.2.2.1 a.1.1 a.1.2.1 a.2.1.2.1 false a.2.1.2.2
def job (a : Request F) : Single F :=
  (left a,(Rack.unionAt (right a),Mix.union a.2.2.2.1 a.2.2.2.2),a.1.2.2.2)

structure Draft (δ : ℝ) (a : Request F) (G : Grid F) (d : ℝ) : Prop where
  one : 1 ≤ d
  probes : ∀ c, (Mix.tally (Rack.batch (right a) c):ℝ) ≤ d
  rows : ∀ c, ((Mix.get a.2.2.2.1 c).1:ℝ) ≤ d
  arms : ∀ c, ((Mix.get a.2.2.2.2 c).1:ℝ) ≤ d
  fee : oneCost δ (job a) d
  output : once (job a) = G

theorem paid_draft (a : 0 < δ) : Bill F (Draft (F:=F) δ) := by
  apply Bill.uniform
  intro I x y T e
  have b : Budget T := fun i => (e i).one
  have j := (Fixed.var (F:=F)).paid x b
  have h := (show Fixed F (right (F:=F)) by circuit).paid x b
  have q := h.seq (Rack.paid (F:=F) b (fun i => (e i).probes))
  have u := j.snd.snd.snd.seq (Mix.union_paid (F:=F) b (fun i => (e i).rows) (fun i => (e i).arms))
  have t : Paid F x (fun i => job (x i)) T :=
    ((show Fixed F (left (F:=F)) by circuit).paid x b).pair ((q.pair u).pair j.fst.snd.snd.snd)
  exact (t.seq (paid_once a (fun i => (e i).fee))).congr fun i => (e i).output


def Block (δ : ℝ) (a : Request F) (G : Grid F) (d : ℝ) : Prop :=
  1 ≤ d ∧ (if a.1.2.1 = 0 then a.1.2.2.2 = G else Draft δ a G d)

theorem paid_block (h : 0 < δ) : Bill F (Block (F:=F) δ) := by
  let U : Row (Request F) (Grid F) := fun a G d => a.1.2.2.2 = G ∧ 1 ≤ d
  apply Bill.by_flag (fun a => decide (a.1.2.1 = 0)) (by circuit)
    (Bill.fit (P:=U) (fun a => a.1.2.2.2) (by circuit) (fun w => w)) (paid_draft h)
  intro a G d w
  refine ⟨w.1,?_,?_⟩
  · intro y
    have f := w.2
    rw [ite_eq_left (of_decide_eq_true y)] at f
    exact ⟨f,w.1⟩
  intro y
  have f := w.2
  rw [ite_eq_right (fun e => y (decide_eq_true e))] at f
  exact f

variable {B' : Mem (Mix.Reg F N)}
    (v : Stored p q K J l (o+t) s uid T₀ D₀ T a₀ b₀)
    (height : 6*(Ridge.finish p q + 1) ≤ S*h)
    (ext : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (inc : Moor.incoming s uid T₀ D₀ o (o+t) ≤ Rack.scope B' o t)
    (bounds : Rack.BatchBound p q a₁' (o+t) n)
    (records : ∀ i < n, Mix.Records (Rack.atIds a₁' (o+t+i)) (B' (o+t+i)))
    (distinct : Mix.consistent (Rack.scope B' (o+t) n))
    (fresh : ∀ c j y, Rack.scope B' (o+t) n c j y →
      (∀ i ∈ (T₀ (o+t)).chart.dom, uid i ≠ j) ∧ j ∉ Zone.arms K (Ridge.rank p q))
    (ok : o+(t+n) ≤ Ridge.finish p q)

local notation "go₀" => (((o,t,n,G),(a₁',S*h,l),(T,a₀,b₀)) : Request F)
local notation "next₀" => (Rack.unionAt (a₁',o+t,n))
local notation "room₀" => (Rack.scope B' o (t+n))
local notation "probes₀" => (Rack.scope B' (o+t) n)
local notation "toll₀" => (Ramp.toll δ K R h S L p q (law D₀) o t n)
local notation "price₀" => (area K R p q o (t+n))
local notation "left₀" => (Debt.value (law D₀) price₀ (K*h) o t)

include z bounds ok
include v height ext inc records distinct fresh
theorem handoff
    (start : Moor.Active B₀ room₀ (Moor.current s uid T₀ o) G) :
    ∃ G', Draft δ go₀ G' toll₀ ∧
      Moor.Active B₀ probes₀ (Moor.current s uid T₀ (o+t)) G' := by
  have y := Bridge.internal z bounds ok
  have b : Mix.Indexed next₀ probes₀ := (Rack.records records).indexed distinct
  rw [Rack.scope_add] at start
  have g := v.pass (β:=left₀) z height ext inc le_rfl y rfl b (v.avoids ext fresh) start
  have f : right go₀ = (a₁',o+t,n) := rfl
  have e : left go₀ = query T a₀ o t (S*h) false l := rfl
  refine ⟨_,⟨toll_one z,?_,?_,?_,?_,?_⟩,g.2⟩
  · intro c
    rw [f]
    exact (Nat.cast_le.mpr (Bridge.probes z bounds ok c)).trans (toll_ge z c)
  · intro c
    exact (Nat.cast_le.mpr ((v.width c).trans
      (Nat.le_mul_of_pos_left _ z.scale.pos))).trans (toll_ge z c)
  · intro c
    exact (Nat.cast_le.mpr (v.size c z.level)).trans (toll_ge z c)
  · rw [job,e,f]
    exact g.1
  rw [job,e,f]
end Resume
open Bridge
variable {A₀ : Type} {a₁' : Rack.ListAt} {c : Bool}
    {ι : Type} {w : ι → ℝ} {d : ℝ}

variable {B' : Mem (Mix.Reg F N)} {view : A₀ → Index × Bridge.Book F}
    {run : Cascade.Act F A₀}
    {x₀ x₁ x₂ : A₀}
    {Inv : ℕ → (ℕ → Station.Node F N) → (ℕ → Stroke F N) → A₀ → Prop}

namespace System
variable (v : System δ p q K R h S L J l s uid a₁' B' B₀ view Inv run)
include v

local notation "cost₀" => (price δ K R h S L p q)
local notation "toll₀" => (toll δ K R h S L p q)
local notation "act₀" => (Cascade.Solve run (Bridge.move view δ))

theorem reopen (st : Inv (o+t) T₁ D₁ x₁)
    (g : o+(t+n) ≤ Ridge.finish p q) (a : 0 < t)
    (w : Moor.Active B₀ (Rack.scope B' o (t+n)) (Moor.current s uid T₁ o) G) :
    ∃ G', Resume.Draft δ ((o,t,n,G),view x₁) G' (toll₀ (law D₁) o t n) ∧
      Moor.Active B₀ (Rack.scope B' (o+t) n) (Moor.current s uid T₁ (o+t)) G' := by
  have r := v.read st
  have u : ∀ i < n, o+t+i < Ridge.finish p q := fun i h => by omega
  have y : Rack.BatchBound p q a₁' (o+t) n :=
    ⟨fun i h => v.directory.small _ (u _ h)⟩
  have z := v.directory.consistent (o+t) n (by omega)
  obtain ⟨G',m,k⟩ := Resume.handoff v.means (r.data (by omega)) v.height
    v.directory.external (r.arrivals (o:=o) rfl) y
    (fun i h => v.directory.records _ (u i h)) z
    (fun c j y m => by
      obtain ⟨i,h,e⟩ := m
      exact ⟨r.fresh _ (Nat.le_add_right _ _) (u i h) _ _ _ e,
        v.directory.avoids _ (u i h) _ _ _ e⟩)
    g w
  refine ⟨G',?_,k⟩
  rw [show view x₁ = ((a₁',S*h,l),(view x₁).2) from Prod.ext r.index rfl]
  exact m

end System
end NR15.Flag.Aux.Ramp

