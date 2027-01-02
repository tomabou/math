import NR15.Wire.Layout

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
  {e : Meter F X} {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}


abbrev Args (F X P : Type) := Pack F X P × ℕ × ℕ
abbrev Start (F X P : Type) := Flow.Input (Machine F X P × ℕ) (Msg F)
def launch (sens : Sensor F X) (a : Args F X P) : Start F X P :=
  let v := a.1
  let z := (cellAt sens v 0,0)
  ((a.2.1,length v,a.2.2),
    tab z (length v) (fun i => (cellAt sens v i,0)),WP.blank F)

variable {u : Pack F X P}
local notation "sys₀" => net sens core d slack u B K ρ

theorem launch_eq (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε)
    (u : Pack F X P) (B n : ℕ) (K ρ : ℝ) :
    launch sens (u,B,n) = ((B,length u,n),starting (net sens core d slack u B K ρ).start,WP.blank F) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  by_cases h : i < length u
  · simp only [launch,starting,net,tab_in _ _ h]
  simp only [launch,starting,net,tab_out _ _ (le_of_not_gt h)]

def executes (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε) :
    Row (Args F X P) (Reply F) :=
  let h := prog sens core d slack
  fun a r t => 1 ≤ t ∧ (length a.1:ℝ) ≤ t ∧
    Executes (Flow.delivery (h.cmd (WP.blank F)) h.write h.need real (WP.blank F)) onward
      (launch sens a) (WP.done r) t

theorem pay_launch {args : I → Args F X P} {cost : I → ℝ}
    (sens : Sensor F X) (b : Budget cost) (h : ∀ i, (length (args i).1:ℝ) ≤ cost i) :
    Paid F args (fun i => launch sens (args i)) cost := by
  have a := Fixed.var (F:=F) (X:=Args F X P)
  have x := Fixed.var (F:=F) (X:=Args F X P × ℕ)
  have u : Fixed F (fun a : Args F X P => length a.1) := by circuit
  have s := fixed_cellAt (P:=P) sens
  have base := ((a.fst.pair (.num 0)).seq s).pair (.num 0)
  have v := ((x.fst.fst.pair x.snd).seq s).pair (.num 0)
  exact ((a.snd.fst.pair (u.pair a.snd.snd)).paid _ b).pair
    ((u.payTab base v _ b h).pair (fixed_blank.paid _ b))

theorem paid (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε) :
    Bill F (executes sens core d slack) := by
  apply Bill.uniform
  intro I a b T h
  have z : Budget T := fun i => (h i).1
  have w := pay_launch (args:=a) sens z (fun i => (h i).2.1)
  exact (w.seq ((run (prog sens core d slack)).paid (fun i => (h i).2.2))).snd.snd.snd

theorem finish {zEnd : Z} (h : Works sys₀ 1 chan z u.2.2.2)
    (b : 0 < B) (t : 0 ≤ ρ) (v : (B:ℝ)+B ≤ K)
    (x : Shows u.2.1 l) (y : ∀ m ∈ l, real m = true)
    (w : chan (z,false,u.2.2.2) l (zEnd,true,r) i) (e₁ : l.length+i ≤ n*B)
    (o : 1 ≤ fee) (e₂ : (length u:ℝ) ≤ fee)
    (c : finalFee (length u) (n+1) B K ρ ≤ fee) :
    executes sens core d slack (u,B,n+1) r fee := by
  refine ⟨o,e₂,?_⟩
  rw [launch_eq sens core d slack u B _ K ρ]
  exact complete (n:=n) h first b t v x y w e₁ o e₂ c

theorem lower (h : 0 < u.2.2.1.1.2) (v : (u.2.2.1.1.2:ℝ) ≤ ρ) (b : 0 < B)
    (q : ((Source.load u.2.2.1/u.2.2.1.1.2+1:ℕ):ℝ)*ρ + B*((u.2.2.1.1.1:ℝ)+1)+B ≤ K) :
    Works sys₀ (line u 0) (transducer F u.2.2.1 B) () u.2.2.2 := by
  have t : Covers sys₀ (bottom u) (Source.act F u.2.2.1 B)
      (u.2.2.1,false,u.2.2.2) :=
    last.cover (e:=Source.setup F u.2.2.1 B) rfl
      (Source.sound F (show 0 < bottom u by unfold bottom;omega) h v b q)
  rw [show line u 0 = bottom u by rw [line,bottom,Nat.sub_zero]]
  intro xs m i j v₁ l t₁ path hr ans
  exact source rfl t path hr ans

end Wire
end NR15.WP
