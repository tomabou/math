import WLMI.BodyHeight.RealProducts
import WLMI.Uniformity.TwinModerate
import WLMI.Height.DropDense

/-! # Returning ranks through the generated rate table and dense verification -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q : ℕ} {L : List Event} {x : V}

def rankRepr (p : Flag.Price q) : V := .array fun i =>
  .prod (.real (p (i,false))) (.real (p (i,true)))

def familyRepr (A : Flag.Family ℚ q) : V :=
  (vec (Fin q) (vec (Flag.Color (Fin q)) (base (@Eq ℚ)))).repr A

theorem rate_values (D : Flag.Family ℚ (q+m)) (p : Flag.Price q) :
    out (tree (Flag.ratesCode (K:=ℚ) (n:=q) (m:=m)).program)
      (.prod (familyRepr D) (rankRepr p)) =
      .array (fun j => .real (Flag.rates D p j)) := by
  have h := (Twin.Proofs.WLMI.Flag.ratesCode (n:=q) (m:=m) (base (@Eq ℚ))).erased (D,p)
  have he := congrArg Prod.fst h
  simp only [paint,(Flag.ratesCode (K:=ℚ) (n:=q) (m:=m)).spec] at he
  unfold out
  rw [erase_observe]
  exact he

theorem rate_transfer (D : Flag.Family ℚ (q+m)) (p : Flag.Price q)
    (h : Args (Level w u L d) (rankRepr p)) :
    Args (Level w u L d) (out (tree (Flag.ratesCode (K:=ℚ) (n:=q) (m:=m)).program)
      (.prod (familyRepr D) (rankRepr p))) := by
  rw [rate_values]
  apply Args.array
  intro j
  unfold Flag.rates
  rw [max_def]
  split
  · unfold Flag.high
    cases hs : Flag.seek p (Flag.meet D j) with
    | none => exact .real (Level.seed .zero)
    | some t =>
      change Args _ (.real (-real t.1))
      rw [(Flag.high_mem hs).2]
      have he := h.read t.2.1.val
      unfold rankRepr at he
      rw [Value.read,dite_eq_left t.2.1.isLt] at he
      rcases t with ⟨_,i,b⟩
      cases b
      · exact he.fst
      · exact he.snd
  · exact .real (Level.seed .zero)

theorem rates_lift (D : Flag.Family ℚ (q+m)) (p : Flag.Price q)
    (hs : Segment w u d L) (h : Args (Level w u L d) (rankRepr p))
    (h1 : x.fst.snd.fst = rankRepr p)
    (h2 : x.snd.snd.snd.fst = out (tree (Flag.ratesCode (K:=ℚ) (n:=q) (m:=m)).program)
      (.prod (familyRepr D) (rankRepr p))) :
    Segment w u d (L ++ ev (tree (Flag.fullZCode (K:=ℚ) (n:=q) (m:=m)).program) x) := by
  apply rank_lift hs
  · exact h1.symm ▸ h
  · rw [h2]
    exact rate_transfer D p h

theorem filtered {K : Type} [Field K] [DecidableEq K] (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.snd.snd.snd.fst.snd.fst)
    (h2 : Args (Level w u L d) x.snd.snd.snd.snd.snd.snd.fst) :
    Segment w u d (L ++ ev (tree (Height.Local.filteredCode (K:=K) (n:=q) (m:=m)).program) x) := by
  let a : Mark := .pair .any (.pair .known .any)
  let b : Mark := .pair .any (.pair .any (.pair .known .any))
  apply Mark.segment (m:=.pair .any (.pair .any (.pair .any (.pair a b)))) _ _ hs
  · rfl
  · exact ⟨trivial,⟨trivial,⟨trivial,
      ⟨⟨trivial,⟨h1,trivial⟩⟩,⟨trivial,⟨trivial,⟨h2,trivial⟩⟩⟩⟩⟩⟩⟩

end WLMI.BodyHeight
