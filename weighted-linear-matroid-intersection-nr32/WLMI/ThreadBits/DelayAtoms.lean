import WLMI.ThreadBits.Laws
import WLMI.ThreadBits.Join
import WLMI.PivotBits.Delayed
import WLMI.Uniformity.TwinRapid

/-! # The scalar operand at each vector and delayed-table lookup -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
    {k l m n r b : ℕ} {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

abbrev vec (n : ℕ) := Twin.vec (Fin n) C.link
abbrev mat (r n : ℕ) := Twin.vec (Fin r) (vec C n)
abbrev slot (r n : ℕ) : Link (Option (Item K r n)) (Option (Item K r n)) :=
  Twin.opt (Twin.pair Twin.same (Twin.pair Twin.same (Twin.pair C.link C.link)))
abbrev box (r n k l : ℕ) : Link (Box K r n k l) (Box K r n k l) :=
  Twin.pair (mat C r n) (Twin.pair (Twin.vec (Fin k) (slot C r n))
    (Twin.pair (Twin.pair (mat C r k) (mat C k n)) (Twin.pair (mat C k l) (mat C l k))))
abbrev store (r n k l : ℕ) : Link (Store K r n k l) (Store K r n k l) :=
  Twin.pair (box C r n k l) (Twin.pair Twin.same Twin.same)

theorem left {M : Mat K m n} (hx : x.fst = C.matrix M) (hm : Table C.g M b) :
    C.safe b (tree (Delay.leftVec (K:=K) (m:=m) (n:=n)).program) x := by
  apply C.table; intro i
  apply C.sigma; intro j
  apply C.times
  · rfl
  · exact C.free rfl
  · unfold Gauss.cell; threadOut C
    change C.small _ ((x.fst.read i.val).read j.val)
    rw [hx]
    exact C.cells (X:=M) hm i j

theorem right {M : Mat K m n} (hx : x.snd = C.matrix M) (hm : Table C.g M b) :
    C.safe b (tree (Delay.rightVec (K:=K) (m:=m) (n:=n)).program) x := by
  apply C.table; intro j
  apply C.sigma; intro i
  apply C.times_right
  · exact C.free rfl
  · exact C.free rfl
  · unfold Gauss.cell; threadOut C
    change C.small _ ((x.snd.read i.val).read j.val)
    rw [hx]
    exact C.cells (X:=M) hm i j

theorem read {v : Vec K k} (h : ∀ i, C.small b (C.code (v i))) (i : Fin k) :
    C.small b (((vec C k).repr v).read i.val) := by
  change C.small b ((Value.array fun i => C.code (v i)).read i.val)
  rw [Value.read,dite_eq_left i.isLt]
  exact h i

theorem dot {v : Vec K k} (hx : x.fst = (vec C k).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Delay.dotCode (K:=K) (k:=k)).program) x := by
  apply C.sigma; intro i
  apply C.times
  · rfl
  · exact C.free rfl
  · threadOut C
    change C.small _ (x.fst.read i.val)
    rw [hx]
    exact read C hv i

theorem entry (L : Laws C) (M : Mat K r n) (i : Fin r) (w : Option (Item K r n))
    (hw : ∀ j e a b', w = some (j,e,a,b') → C.small b (C.code a)) :
    C.safe b (tree (Delay.entryL (K:=K) (r:=r) (n:=n)).program)
      (.prod (C.matrix M) (.prod (.nat i.val) ((slot C r n).repr w))) := by
  apply L.option
  · exact C.free rfl
  · exact fun _ => C.free rfl
  intro y hy
  simp only [Model.Build.proj₂,Model.Build.atom,Model.Build.seq,tree,Twin.instruction,C.out_seq,C.out_snd,Value.snd] at hy
  change ((slot C r n).repr (K:=ℚ) w).maybe = some y at hy
  cases w with
  | none => cases hy
  | some w =>
    obtain ⟨j,e,a,b'⟩ := w
    change some (.prod (.nat j.val) (.prod (.nat e.val) (.prod (C.code a) (C.code b')))) = some y at hy
    injection hy with h
    subst y
    apply C.seq
    · apply C.pair
      · apply C.times
        · rfl
        · exact C.free rfl
        · threadOut C
          exact hw _ _ _ _ rfl
      · exact C.free rfl
    · exact C.free rfl

end WLMI.ThreadBits.Pending
end
