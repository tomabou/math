import Rank2.Prime.Supply

/-! Line equality for defects and column entries. In a bipartite chart at least one of the two nonedges in a line is marked. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open BoolMM Star.Scout

abbrev Task (d m : ℕ) := Code (WeightInput d m) (PrimeReply m)

def piece (col : Bool) (W : Cells m K) (i j : Fin m) :=
  if col then P W j i else gap W i j
def linearity (col : Bool) (W : Cells m K) :=
  ∀ ⦃i j k⦄, Far W i j → Far W i k → Edge W j k → piece col W i j = piece col W i k
def wrong (col : Bool) (W : Cells m K) : Test m := fun j i k =>
  Far W i j ∧ Far W i k ∧ Edge W j k ∧ piece col W i j ≠ piece col W i k

def pieceF (c : Bool) (i j : Fin m) : Code (WeightInput d m) Scalar :=
  if c then getP .snd (.addr j) (.addr i) else getGap .snd (.addr i) (.addr j)

def farF (i j : Fin m) : Code (WeightInput d m) Flag := far .snd (.addr i) (.addr j)
def edgeF (i j : Fin m) : Code (WeightInput d m) Flag := edge .snd (.addr i) (.addr j)

def probeLine (E : Supply d m) (c : Bool) :=
  Star.Scout.probe E.o E.lib (fun j i => farF i j) farF edgeF .fst
    (fun j i => pieceF c i j) (pieceF c)

theorem far_test (h₀ : Ready g h z W) (i j : Fin m) :
    Tests g (farF i j) (z,W) (Far W i j) allowance (roof allowance h) := by
  apply Atomic.test h₀.input
  · simp only [farF,far,ne,both,opposite,Bridge.Scene.same,getH,box,Code.get,Code.atIdx,cap]
    decide
  exact far_iff ..

theorem edge_test (h₀ : Ready g h z W) (i j : Fin m) :
    Tests g (edgeF i j) (z,W) (Edge W i j) allowance (roof allowance h) := by
  apply Atomic.test h₀.input
  · simp only [edgeF,edge,opposite,getH,box,Code.get,Code.atIdx,cap]
    decide
  exact edge_iff ..

theorem piece_label (h₀ : Ready g h z W) (c : Bool) (i j : Fin m) :
    Cost g (pieceF c i j) (z,W) (piece c W i j) allowance (roof allowance h) := by
  apply Atomic.cost h₀.input
  · cases c <;> simp only [pieceF,ite_true,Bool.false_eq_true,ite_false,getP,getR,getGap,
      box,Code.get,Code.atIdx,Code.sub,cap] <;> decide
  cases c <;> rfl

theorem probeLine_ok (ha : Available E T need) (h₀ : Ready g h z W) (c : Bool) :
    Executes T g h 1 (probeLine E c) (z,W) (Found (wrong c W)) := by
  apply ha.probe (X := fun j i => Far W i j) (Y := Far W) (Z := Edge W)
    (v := fun j i => piece c W i j) (u := piece c W)
    (fun j i => far_test h₀ i j) (far_test h₀) (edge_test h₀) _ h₀.alphabet
    (fun j i => piece_label h₀ c i j) (piece_label h₀ c)
  · intro i j k; simp only [wrong,mismatch,targets,and_assoc]
  exact Cost.fst h₀.input.1 _

omit [DecidableEq K] in
theorem column (ht : Full W ∨ Half W) (hs : Silent W s)
    (hi : s i = true) (hj : s j = true) (hk : s k = true)
    (hn : Far W i j) (hu : Far W i k) (e : Edge W j k) :
    P W j i = P W k i := by
  have h := hs.standard
  by_cases hd : Locked W i j
  · exact (hs.components hi hj hk hd hu.2 e).1
  rcases ht with hf|hb
  · exact (hd (hf.lock h hn)).elim
  have hk' := hb.alt e (fun ht => hd (hb.lock h hn (.inr ht)))
  exact (hs.components hi hk hj (hb.lock h hu (.inr hk')) hn.2 (h.back e)).1.symm

def lineCheck (E : Supply d m) (c : Bool) : Task d m :=
  dispatch E.o (probeLine E c) (fun j i k => triple i j k) (pass E.o)

theorem line_ok (ha : Available E T need) (h₀ : Ready g h z W) (hw : Standard W)
    (c : Bool) (ht : c = true → Full W ∨ Half W) :
    Executes T g h 6 (lineCheck E c) (z,W) (Check W 3 (linearity c W)) := by
  apply dispatch_ok (n := 1) E.o h₀.input (probeLine_ok ha h₀ c)
  · rintro j i k ⟨hn,hu,e,hv⟩
    apply three i j k le_rfl
    intro s hm hi hj hk
    have hs := hm.silent hw
    cases c
    · exact hv (hs.line_eq hi hj hk hn.2 hu.2 e)
    exact hv (column (ht rfl) hs hi hj hk hn hu e)
  intro hn
  exact accept _ (fun i j k hv hu e => by_contra fun he => hn j i k ⟨hv,hu,e,he⟩)

end Scan

end Rank2.Prime
