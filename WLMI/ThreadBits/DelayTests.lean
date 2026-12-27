import WLMI.ThreadBits.DelayStep

/-! # Delayed support queries with completely arbitrary sampled sums -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b : ℕ} {z : Box K r n k l} {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem dot_right {v : Vec K k} (hx : x.snd = (vec C k).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Delay.dotCode (K:=K) (k:=k)).program) x := by
  apply C.sigma; intro i
  apply C.times_right
  · exact C.free rfl
  · exact C.free rfl
  · threadOut C
    change C.small _ (x.snd.read i.val)
    rw [hx]
    exact read C hv i

theorem colTest (L : Laws C) (h : Joint C.g (Stored z) b) (i : Fin r) (x : V) :
    C.safe b (tree (Delay.colTest (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (.prod (handle C z) (.nat i.val)) x) := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq
    · apply C.pair
      · apply C.seq (C.free rfl)
        erw [C.out_fst]
        exact (Lquery L h i).check
      · exact C.free rfl
    apply dot C (v:=z.P.row i) _ (fun j => C.bound h (.p i j))
    threadOut C
    exact (Lquery L h i).value
  · exact C.free rfl

theorem slotRow (L : Laws C) (h : Joint C.g (Stored z) b) (j : Fin k) (x : V) :
    C.safe b (tree (Delay.slotRowCode (K:=K) (r:=r) (n:=n)).program)
      (.prod x ((handle C z).snd.fst.read j.val)) := by
  rw [slot_read]
  apply L.option
  · exact C.free rfl
  · exact fun _ => C.free rfl
  intro y hy
  erw [C.out_snd] at hy
  change ((slot C r n).repr (K:=ℚ) (z.items j)).maybe = some y at hy
  cases he : z.items j with
  | none => rw [he] at hy; cases hy
  | some w =>
    obtain ⟨i,e,a,b'⟩ := w
    rw [he] at hy
    change some (.prod (.nat i.val) (.prod (.nat e.val) (.prod (C.code a) (C.code b')))) = some y at hy
    injection hy with h'
    subst y
    apply C.seq
    · apply C.pair
      · apply C.times
        · rfl
        · exact C.free rfl
        · threadOut C
          exact C.bound h (.a j i e a b' he)
      · apply C.times
        · rfl
        · exact C.free rfl
        · threadOut C
          exact C.bound h (.b j i e a b' he)
    · exact C.free rfl

theorem rowTest (L : Laws C) (h : Joint C.g (Stored z) b) (e : Fin n) (x : V) :
    C.safe b (tree (Delay.rowTest (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (.prod (handle C z) (.nat e.val)) x) := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq
    · apply C.pair
      · apply C.table; intro i
        apply C.seq (C.free rfl)
        simp only [id_eq]
        threadOut C
        exact slotRow L h i x
      · apply C.seq (C.free rfl)
        erw [C.out_fst]
        exact (Rquery h e).check
    apply dot_right (v:=z.Q.col e) _ (fun j => C.bound h (.q j e))
    threadOut C
    exact (Rquery h e).value
  · exact C.free rfl

end WLMI.ThreadBits.Pending
end
