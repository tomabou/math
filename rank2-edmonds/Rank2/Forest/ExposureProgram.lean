import Rank2.Forest.ExposureMotion

/-! Continuation contracts with a single common exit reserve.
Branch decisions consume one unit apiece in addition to the
program evaluating the condition. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}

abbrev Request (m : ℕ) := ∀ (K : Type) [Field K], Surface m K → Prop

def observe (P : Claim m) : Request m := fun K _ M => P K (normal M)
def need (G : Roads m) (P : Claim m) : Request m :=
  fun K _ M => Safe G M ∧ P K (normal M)
def withClaim (A : Request m) (P : Claim m) : Request m :=
  fun K _ M => A K M ∧ P K (normal M)
def withWindow (A : Request m) (σ : Fin 6 → Fin m) : Request m :=
  fun K _ M => A K M ∧ Tiny (window M σ)
def before (A B : Request m) := ∀ {K : Type} [Field K] {M : Surface m K}, A K M → B K M

def askFee (k : ℕ) := queryW k + 1
def testFee (k : ℕ) := alarmW k + 1
def unitFee (k : ℕ) := askFee k + 40*testFee k
def reserve (m k : ℕ) := exitW m k + 9

abbrev Answer (d m k : ℕ) := Code (Desk d m k) (Emergence m)

def capH (f : Gear d m k) (j : ℕ) :=
  let h := Book.factorH j
  max (f.heat j) (max (queryH k h) (max (alarmH k h) (max (exitH k h) h)))

def Solves (f : Gear d m k) (i w : ℕ) (A : Request m) :=
  ∃ p : Answer d m k, ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h j : ℕ}
    {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {u : Fin m → K} {D : Book m k K},
    State g h j z a C b (6*i) u D → A K D.flat →
    Yields g p (entry z u D) (Exposure a C b) (w+reserve m k) (capH f j)

variable {A B : Request m} {P Q : Claim m} {f : Gear d m k} {l : ℕ}

theorem Solves.reduce (p : Solves f i w A) (le : w ≤ l) (hh : before B A) :
    Solves f i l B := by
  obtain ⟨p,hp⟩ := p
  exact ⟨p,fun e h => (hp e (hh h)).weaken (Nat.add_le_add_right le _) le_rfl⟩

theorem Solves.infer (p : Solves f i w A) (hh : before B A) :
    Solves f i w B := p.reduce le_rfl hh

theorem Solves.pay (p : Solves f i w A) (le : w ≤ l) : Solves f i l A :=
  p.reduce le (fun e => e)

theorem unsat (x : Fin m) (hh : ∀ {K : Type} [Field K] {M : Surface m K}, A K M → False) :
    Solves f i w A :=
  ⟨reply (incumbent d m k) x x x,fun _ e => (hh e).elim⟩

theorem ask (p : Tag m) (hk : ∀ v : Bool, Solves f i w (withClaim A (Play.flag p v))) :
    Solves f i (askFee k+w) A := by
  obtain ⟨q,hq⟩ := hk true
  obtain ⟨r,hr⟩ := hk false
  refine ⟨.cond (query d k p) q r,?_⟩
  intro K _ _ g h j z a C b u D e hh
  refine (Yields.cond (query_ok e.data p)
    (fun h => hq e ⟨hh,iff_of_true rfl h⟩)
    (fun h => hr e ⟨hh,iff_of_false Bool.false_ne_true h⟩)).weaken ?_ ?_
  · unfold askFee; omega
  unfold capH; dsimp only; omega

theorem check (σ : Fin 6 → Fin m) (hk : Solves f i w (withWindow A σ)) :
    Solves f i (testFee k+w) A := by
  obtain ⟨p,hp⟩ := hk
  refine ⟨.cond (alarm k σ f.reserve) (leave k σ f.reserve) p,?_⟩
  intro K _ _ g h j z a C b u D e hh
  refine (Yields.cond (alarm_ok e.data σ f.reserve)
    (fun h₀ => (leave_ok e.data e.current h₀ f.reserve).weaken
      (show exitW m k ≤ w+reserve m k by unfold reserve; omega)
      (show exitH k (Book.factorH j) ≤ capH f j by unfold capH; dsimp only; omega))
    (fun h₀ => hp e ⟨hh,not_not.mp h₀⟩)).weaken ?_ ?_
  · unfold testFee; omega
  unfold capH; dsimp only; omega

end Rank2.Expose.Device

