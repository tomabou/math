import NR15.Probes.Fare

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}


variable {opt : Option Test}

def trophy (D : Level M) (C : Columns F) (T : Caps) : Option Test → Prop
  | .none => True
  | some t => M.prize T D.cut (C t.2.1) (C t.2.2)

def lost (R V : Finset ℕ) (A C : Columns F) (t : Test) :=
  Miss R V A (C t.2.1) (C t.2.2)

inductive Outcome (M : Model R V A) (C : Columns F) (q : Atlas R V A) (r : Reply F) :
    Schedule → Option Test → Prop
  | stop : M.Desk 0 [] q r → Outcome M C q r [] .none
  | skip {t : Test} {xs : Schedule} {opt : Option Test} : lost R V A C t → Outcome M C q r xs opt →
    Outcome M C q r (t::xs) opt
  | win {t : Test} {xs : Schedule} : M.Hit (t.1+1) [] q r (C t.2.1) (C t.2.2) →
    Outcome M C q r (t::xs) (some t)

def Limit (box : Station D Z Y) (p q : Atlas R V A) (y : Y)
    (G : Finset ℕ) (C : Columns F) (opt : Option Test) (n k : ℕ) :=
  ∀ T, Grant D G q T → box.Safe q T y → trophy D C T opt →
    k*M.scale ≤ assetsAt box p q G T y n

def sent (D : Level M) (vecs : Mem (Vector F)) (t : Test) (s : Log F) :=
  s.send D (entry D vecs t.2.1) (entry D vecs t.2.2)

theorem Limit.skip
    (x : Trial R G C t) (v : box.log ys₀ = sent D vecs t (box.log y))
    (w : box.Fail p o y ys₀ (entry D vecs t.2.1) (entry D vecs t.2.2) j)
    (z : o.Next q) (m : Limit box o q ys₀ G C opt n k) :
    Limit box p q y G C opt (n+1) (j+k) := by
  intro T a b u₀
  obtain ⟨s,r⟩ := w q T z a.patron b (a.test x)
  have l := m _ a s u₀
  have h := pay_both x.one x.two x.distinct D vecs (box.log y)
  rw [assetsAt,v,sent] at l
  rw [Station.cost] at r
  change _ ≤ _ + (Line.fare D (box.log y) t.2.1 t.2.2 + _) at r
  rw [assetsAt,Nat.succ_mul n,Nat.add_mul j k]
  omega

theorem limit_win (x : Trial R G C t)
    (w : box.Won p q y (entry D vecs t.2.1) (entry D vecs t.2.2) (C t.2.1) (C t.2.2) j) :
    Limit box p q y G C (some t) (n+1) j := by
  intro T a b u₀
  have r := w _ _ (.refl q) a.patron b (a.test (vecs:=vecs) x).1 u₀
  have h := pay_both x.one x.two x.distinct D vecs (box.log y)
  rw [Station.cost] at r
  change _ ≤ _ + (Line.fare D (box.log y) t.2.1 t.2.2 + _) at r
  rw [assetsAt,Nat.succ_mul n]
  omega

def ResultAt (D : Level M) (chan : Channel F Z) (box : Station D Z Y)
    (p : Atlas R V A) (y : Y) (r₀ : Reply F)
    (G : Finset ℕ) (C : Columns F) (vecs : Mem (Vector F)) (xs : Schedule) :=
  ∃ (q : Atlas R V A), ∃ r opt l z k, p.Next q ∧ Outcome M C q r xs opt ∧
    List.IsPrefix l (tests D vecs xs) ∧ chan (box.see y,false,r₀) l (z,true,r) k ∧
    Limit box p q y G C opt xs.length k

end Wire
end NR15.WP
