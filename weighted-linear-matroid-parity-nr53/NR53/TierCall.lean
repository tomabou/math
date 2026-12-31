import NR53.TierUnits
import NR53.TierRoot

/-! One ordinary procedure for all W.7 tiers. The surviving singleton count for routing remains that at the start of this stage, even on a restart. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable [DecidableEq F]

section

abbrev Request (F : Type) := Loom F × ℕ × ℕ × Bool

def cut (k : ℕ) (x : Request F) := k*x.2.1^8

def invoke (k : ℕ) (x : Request F) :=
  if x.2.2.2 = true then x.1.rapid
  else if x.2.1^8 < x.2.2.1 then x.1.upper (cut k x)
  else if x.2.2.1 < x.2.1^5 then x.1.bottom
  else x.1.middle (cut k x)

def amount (u t : ℕ) (b : Bool) (g : ℕ) :=
  if b then whole u else if u^8 < t then high u else if t < u^5 then low u g else mid u g

def fee (k : ℕ) (x : Request F) := amount x.2.1 x.2.2.1 x.2.2.2 (x.1.profit (invoke k x))

theorem fixed_cut (k : ℕ) : Fixed F (cut (F:=F) k) :=
  (Fixed.num k).times (Fixed.var.snd.fst.seq (fixed_power 8))

omit [Field F] [DecidableEq F] in
theorem budget {v : I → ℕ} {x : I → Request F} {N : I → ℕ} (h : 0 < δ)
    (p : ∀ i, 0 < (x i).2.1) (b : ∀ i, 0 < N i) (l : ∀ i, 0 < v i) :
    Budget (fun i => (v i:ℝ)*rate δ (x i).2.1 (N i)) :=
  fun i => price_low (p i) (b i) h.le (l i)

theorem pick {X Y : Type} {x : I → X} {v w : I → ℕ} {r : I → ℝ} {y z : I → Y}
    {p : I → Prop} [DecidablePred p] {test : X → Bool}
    (a : Budget (fun i => (v i:ℝ)*r i)) (b : Budget (fun i => (w i:ℝ)*r i))
    (g : Fixed F test) (q : ∀ i, test (x i) = decide (p i))
    (l : Paid F x y (fun i => (v i:ℝ)*r i))
    (m : Paid F x z (fun i => (w i:ℝ)*r i)) :
    Paid F x (fun i => if p i then y i else z i)
      (fun i => (↑(if p i then v i else w i):ℝ)*r i) := by
  have s := (g.paid x (T:=fun i => if p i then (v i:ℝ)*r i else (w i:ℝ)*r i)
    (fun i => by dsimp only; split; exact a i; exact b i)).congr q
  exact (conditional a b s l m).mono (fun i => by split <;> exact le_rfl)

omit [DecidableEq F] in
theorem bounds {x : I → Request F} {N : I → ℕ}
    (p : ∀ i, 0 < (x i).1.r) (a : ∀ i, (x i).1.r ≤ (x i).2.1^12)
    (b : ∀ i, spanSize (x i).1.baseInput ≤ N i) (h : 0 < δ)
    {v : I → ℕ} (l : ∀ i, 0 < (x i).2.1 → 0 < v i) :
    Budget (fun i => (v i:ℝ)*rate δ (x i).2.1 (N i)) := by
  have w (i) : 0 < (x i).2.1 := Nat.pos_of_ne_zero fun e => by
    have := (p i).trans_le (a i)
    simp [e] at this
  have z (i) : 0 < N i := (p i).trans_le ((Nat.le_add_right _ _).trans (b i))
  exact budget (x:=x) h w z (fun i => l i (w i))

end

/-! W.7. Uniform raw implementation with a cost depending on the tier and the actual net gain. -/
set_option maxHeartbeats 900000 in
theorem paid_invoke (k : ℕ) (h : 0 < δ) (x : I → Request F) (N : I → ℕ)
    (p : ∀ i, 0 < (x i).1.r) (a : ∀ i, (x i).1.r ≤ (x i).2.1^12)
    (b : ∀ i, spanSize (x i).1.baseInput ≤ N i) :
    Paid F x (fun i => invoke k (x i))
      (fun i => (fee k (x i):ℝ)*rate δ (x i).2.1 (N i)) := by
  let r := fun i => rate δ (x i).2.1 (N i)
  let t := fun i => (x i).1
  let u := fun i => (x i).2.1
  let m := fun i => (u i)^12
  let l := fun i => cut k (x i)
  let v := fun i => low (u i) ((t i).profit (t i).bottom)
  let w := fun i => mid (u i) ((t i).profit ((t i).middle (l i)))
  have hh := bounds (x:=x) p a b h (v:=fun i => high (u i))
    (fun i hi => by unfold high u;positivity)
  have hm := bounds (x:=x) p a b h (v:=w)
    (fun i hi => by unfold w mid u;positivity)
  have hl := bounds (x:=x) p a b h (v:=v)
    (fun i hi => by unfold v low u;positivity)
  have hf := bounds (x:=x) p a b h (v:=fun i => whole (u i))
    (fun i hi => by unfold whole u;positivity)
  have full : Paid F x (fun i => (t i).rapid) (fun i => (whole (u i):ℝ)*r i) :=
    Paid.input.fst.seq ((paid_full t p m N a b h).mono (fun i => le_of_eq (whole_eq ..)))
  have highCall : Paid F x (fun i => (t i).upper (l i)) (fun i => (high (u i):ℝ)*r i) :=
    (Fixed.var.fst.pair (fixed_cut k) |>.paid x hh).seq
      ((paid_upper t p m N a b h l (fun i => cut_eq (u i) k)).mono
        (fun i => le_of_eq (high_eq ..)))
  have med : Paid F x (fun i => (t i).middle (l i)) (fun i => (w i:ℝ)*r i) :=
    (Fixed.var.fst.pair (fixed_cut k) |>.paid x hm).seq
      ((paid_middle t p m N a b h l (fun i => cut_eq (u i) k)).mono
        (fun i => le_of_eq (mid_eq ..)))
  have bot : Paid F x (fun i => (t i).bottom) (fun i => (v i:ℝ)*r i) :=
    Paid.input.fst.seq ((paid_bottom t p m N a b h).mono (fun i => le_of_eq (low_eq ..)))
  have f := Fixed.var (F:=F) (X:=Request F)
  have j := pick (p:=fun i => (x i).2.2.1 < (u i)^5) hl hm
    (f.snd.snd.fst.lt (f.snd.fst.seq (fixed_power 5))) (fun _ => rfl) bot med
  have jj := pick (p:=fun i => (u i)^8 < (x i).2.2.1) hh
    (fun i => by dsimp only; split; exact hl i; exact hm i)
    ((f.snd.fst.seq (fixed_power 8)).lt f.snd.snd.fst) (fun _ => rfl) highCall j
  have jjj := pick (p:=fun i => (x i).2.2.2 = true) hf
    (fun i => by dsimp only; split; exact hh i; split; exact hl i; exact hm i)
    f.snd.snd.snd (fun _ => by simp) full jj
  apply jjj.mono
  intro i
  unfold fee amount invoke v w l t u
  split_ifs <;> exact le_rfl

end NR53.Interval
