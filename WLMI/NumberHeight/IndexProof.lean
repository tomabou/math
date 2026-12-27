import WLMI.NumberHeight.IndexFold

/-! # Fixing the number of digits in the product layout fixes its arithmetic depth -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

theorem numeric (D : Numbers C) (hp : Well i p) : Works C i p := by
  induction p with
  | atom o =>
    intro b he hb x hx
    exact ⟨basic_safe D hp hx,basic_out D hp he hb hx⟩
  | seq p q ip iq =>
    intro b he hb x hx
    rw [Well] at hp
    rw [depth,rise_add]
    obtain ⟨u,v⟩ := ip hp.1 he hb hx
    have g := rise_in (depth p) b
    obtain ⟨w,y⟩ := iq hp.2 (he.trans g) (hb.trans g) v
    rw [C.out_seq]
    exact ⟨C.seq (C.mono u (rise_in ..)) w,y⟩
  | pair p q ip iq =>
    intro b he hb x hx
    rw [Well] at hp
    rw [depth,C.out_pair]
    obtain ⟨u,v⟩ := ip hp.1 he hb hx
    obtain ⟨w,y⟩ := iq hp.2 he hb hx
    have left := rise_le (Nat.le_add_right (depth p) (depth q)) b
    have right := rise_le (Nat.le_add_left (depth q) (depth p)) b
    exact ⟨C.pair (C.mono u left) (C.mono w right),(v.mono left).prod (y.mono right)⟩
  | branch p q z ip iq iz =>
    intro b he hb x hx
    rw [Well] at hp
    rw [depth,C.out_branch]
    obtain ⟨u,v⟩ := ip hp.1 he hb hx
    obtain ⟨w,y⟩ := iq hp.2.1 he hb hx
    obtain ⟨w',y'⟩ := iz hp.2.2 he hb hx
    have e : rise (depth q) b ≤ rise (depth p + depth q + depth z) b := rise_le (by omega) _
    have f : rise (depth z) b ≤ rise (depth p + depth q + depth z) b := rise_le (by omega) _
    refine ⟨C.branch (C.mono u (rise_le (by omega) _)) (C.mono w e) (C.mono w' f),?_⟩
    split
    · exact y.mono e
    · exact y'.mono f
  | option p q z ip iq iz =>
    intro b he hb x hx
    rw [Well] at hp
    rw [depth,D.fit.option]
    obtain ⟨u,v⟩ := ip hp.1 he hb hx
    obtain ⟨w,y⟩ := iq hp.2.1 he hb hx
    have e : rise (depth q) b ≤ rise (depth p + depth q + depth z) b := rise_le (by omega) _
    have f : rise (depth p) b ≤ rise (depth p + depth q) b := rise_le (by omega) _
    have t := rise_in (depth p + depth q) b
    have full (v' : V) (ev : (C.out p x).maybe = some v') :=
      iz hp.2.2 (he.trans t) (hb.trans t) ((hx.mono t).prod ((v.maybe ev).mono f))
    rw [rise_add]
    rw [rise_add (depth p + depth q)] at e
    refine ⟨D.laws.option (C.mono u (f.trans (rise_in ..))) (fun _ => C.mono w e)
      (fun v' ev => (full v' ev).1),?_⟩
    cases ev : (C.out p x).maybe with
    | none => exact y.mono e
    | some v' => exact (full v' ev).2
  | table n p ip =>
    intro b he hb x hx
    rw [Well] at hp
    rw [depth,D.fit.table]
    have step (t : Fin n) := ip hp.2 he hb
      (hx.prod ((Clean.nat (t.isLt.le.trans hp.1)).mono hb))
    exact ⟨C.table (fun t => (step t).1),Clean.array (fun t => (step t).2)⟩
  | fold n p q ip iq =>
    rw [Well] at hp
    exact Works.fold D hp.1 (ip hp.2.1) (iq hp.2.2)
  | alarm | sum | repeatUntil | stream | unwind => exact False.elim hp

theorem run (D : Numbers C) (he : 1 ≤ b) (hx : Clean b x) (hp : Well b p)
    (e : rise (depth p) b ≤ j) : C.safe j p x :=
  C.mono (numeric D hp he le_rfl hx).1 e

end WLMI.ThreadBits.Indexing
