import NR15.Root.BandShape
import NR15.Root.Query

/-! Precompute long factors and make long requests. All dimensions
are runtime data, including the band width. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Bands
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {input : I → X} {T W x y z : I → ℝ} {ε : ℝ}
  {r n m q w : I → ℕ} {d : ℕ}
  {p a b : I → Grid F} {u v : I → Mem ℕ}

theorem FactorCode.pay_tall (h : Shape r n q q w x y y W T d ε)
    (hq : ∀ i, 0 < q i) (fit : ∀ i, q i ≤ n i)
    (square : ∀ i, (q i:ℝ)^(9/4+ε) ≤ T i)
    (pr : Paid F input r T) (pn : Paid F input n T) (pq : Paid F input q T)
    (pw : Paid F input w T)
    (pa : Paid F input a T) (pu : Paid F input u T) :
    Paid F input (fun i => build (n i) (q i) (a i) (u i)) T := by
  obtain ⟨inv,fwd,back⟩ := assemble h.slack hq fit
    (fun i => (h.areas.1 i).2.2) square pn pq pa pu
  have mul := h.multiply pr pn pw pq pq fwd inv.snd
  exact inv.pair (mul.pair back)

namespace Query

theorem pay_finish (budget : Budget T) (area : Box n m T)
    (hn : Paid F input n T) (hm : Paid F input m T)
    (hp : Paid F input p T) (hu : Paid F input u T) (hv : Paid F input v T)
    (mul : Paid F input (fun i =>
      Rect.multiply (Chart.rightSide (n i) (q i) (a i) (u i))
        (FactorCode.gather (q i) (m i) (b i) (v i)) (n i) (q i) (m i)) T) :
    Paid F input (fun i => read (n i) (m i) (q i) (p i) (a i) (b i) (u i) (v i)) T := by
  let V := (ℕ × ℕ) × Grid F × (Mem ℕ × Mem ℕ) × Grid F
  have h := Fixed.var (F := F) (X := V)
  have t := Fixed.var (F := F) (X := (V × ℕ) × ℕ)
  have z := t.fst.fst.snd
  have i := z.snd.fst.fst.get t.fst.snd
  have j := z.snd.fst.snd.get t.snd
  have c := ((z.fst.get i).get j).sub ((z.snd.snd.get t.fst.snd).get t.snd)
  exact ((hn.pair hm).pair (hp.pair ((hu.pair hv).pair mul))).seq
    (h.fst.fst.payRect h.fst.snd c _ budget area)

theorem pay_tall (h : Shape r n m q w x y z W T d ε)
    (hr : Paid F input r T) (hn : Paid F input n T) (hw : Paid F input w T)
    (hm : Paid F input m T) (hq : Paid F input q T)
    (hp : Paid F input p T) (ha : Paid F input a T) (hb : Paid F input b T)
    (hu : Paid F input u T) (hv : Paid F input v T) :
    Paid F input (fun i => read (n i) (m i) (q i) (p i) (a i) (b i) (u i) (v i)) T := by
  obtain ⟨nm,nq,qm⟩ := h.areas
  have l := pay_left h.budget nq hn hq ha hu
  have o := pay_right h.budget qm hq hm hb hv
  exact pay_finish h.budget nm hn hm hp hu hv (h.multiply hr hn hw hq hm l o)

theorem pay_wide (h : Shape r m n q w y x z W T d ε)
    (hr : Paid F input r T) (hn : Paid F input n T) (hw : Paid F input w T)
    (hm : Paid F input m T) (hq : Paid F input q T)
    (hp : Paid F input p T) (ha : Paid F input a T) (hb : Paid F input b T)
    (hu : Paid F input u T) (hv : Paid F input v T) :
    Paid F input (fun i => read (n i) (m i) (q i) (p i) (a i) (b i) (u i) (v i)) T := by
  obtain ⟨mn,mq,qn⟩ := h.areas
  have l := pay_left h.budget qn.flip hn hq ha hu
  have o := pay_right h.budget mq.flip hq hm hb hv
  exact pay_finish h.budget mn.flip hn hm hp hu hv (h.wide hr hn hw hq hm l o)

end Query
end NR15.Root
