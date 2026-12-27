import WLMI.ColorHeight.TimeInput

/-! # The sequence of far digits with a semantic bound on each call -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model LV Height Height.Flow BodyHeight
open Twin (Link tree)
open WeightBits (Ext)
variable {K : Type} [Field K] [DecidableEq K]
    {k q w n r l fee err t : ℕ} {C : Machine K}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable (E : Far.Refiner K n r l fee err) (eE : Twin.Records.WLMI.Far.Refiner C.link E E)

abbrev Retains (C : Machine K) (k q w t : ℕ) (p : Jet K (Far.Request K n r l) (Portal.Header n)) :=
  Keep C k q w (far_request C n r l) (fun s => Holds s (far_request C n r l))
    (fun s v => Rows s v.y) p t

theorem Keep.one (P : Pull C) (D : Ledger C k q w) (hr : Retains C k q w t E.jet) :
    Keep C k q w (far_query C n r l) (fun s x => Query s x.2)
      (fun s x => Answer s x.2) (Far.one E) (0+t) := by
  let c := Far.keep (l:=l) (Copanel.queryCode (K:=K) (n:=n) (r:=r))
  have hc := Twin.Proofs.WLMI.Far.keep (l:=l) C.link (query C n r) (warm C n r)
    _ _ (Twin.Proofs.WLMI.Copanel.queryCode C.link)
  have hd : Keep C k q w (far_query C n r l) (fun s x => Query s x.2)
      (fun s v => Rows s v.y) (E.jet.input c) (0+t) := by
    apply input P c hc _ hr
    intro s x hx _
    exact ⟨s,(Ext.refl s).more (Nat.zero_le _),.prod
      (.array fun i => D.scalar (x.1 i)) (warm_input D hx)⟩
  exact post P hd Far.distribute (fun _ _ _ x y h hx hy => ⟨hx.rounded.move h,hy⟩)

def priceBill (t j : ℕ) := (2+(0+t))*(j+1)

include eE in
theorem Keep.series (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (hr : Retains C k q w t E.jet) (j : ℕ) :
    Keep C k q w (far_opening C n r l) (fun _ _ => True)
      (fun s x => Answer s x.2) (Far.digits E j) (priceBill t j) := by
  have hd := one E P D hr
  induction j with
  | zero =>
    rw [priceBill,Nat.zero_add 1,Nat.mul_one]
    exact input P (Far.keep Copanel.initialCode)
      (Twin.Proofs.WLMI.Far.keep C.link (opening C n r) (query C n r)
        _ _ (Twin.Proofs.WLMI.Copanel.initialCode C.link))
      (fun s x _ _ => ⟨s,(Ext.refl s).more (Nat.zero_le _),Rows.zero,Rows.zero⟩) hd
  | succ j ih =>
    have hh : priceBill t (j+1) = priceBill t j+(2+(0+t)) := Nat.mul_succ _ _
    rw [hh]
    exact link L P (far_digits L P D E eE j).paired ih (input P (Far.keep (Copanel.furtherCode E.pos))
      (Twin.Proofs.WLMI.Far.keep C.link (answer C n r) (query C n r)
        _ _ (Twin.Proofs.WLMI.Copanel.furtherCode C.link E.pos))
      (fun s _ hx _ => ⟨_,(advance s).more (Nat.le_mul_of_pos_left _ D.speed),next E.pos hx⟩) hd)

end WLMI.ThreadBits.Digits.RealTime
