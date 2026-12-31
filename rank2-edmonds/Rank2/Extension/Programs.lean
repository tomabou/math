import Rank2.Extension.Compile

/-! A structural simulation theorem, including table addresses of arbitrary
finite type. Array equality is never tested. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {c : ℕ} {k : Kit I}
  {A B C : Wire}
namespace Compilable
variable {ι : Type}

theorem read {a : Code A (Table ι B)} {j : Code A (Addr ι)}
    (ha : Compilable k a) (hj : Compilable k j) : Compilable k (a.read j) := by
  have g : Compilable k (Code.read .fst .snd : Code (Both (Table ι B) (Addr ι)) B) := by
    refine passive (.read .fst .snd) ?_
    intro K L _ _ _ _ s i x v hx
    have he : x.2 = v.2 := hx.2
    refine ⟨?_,le_rfl⟩
    change Rel s i B (x.1 x.2) (v.1 v.2)
    rw [he]
    exact hx.1 _
  apply ((ha.pair hj).seq g).congr
  intro L _ _ x
  simp [exec,Code.run,Run.bind,Run.pure,add_assoc,max_assoc]

theorem write [DecidableEq ι] {a : Code A (Table ι B)} {j : Code A (Addr ι)}
    {b : Code A B} (ha : Compilable k a) (hj : Compilable k j) (hb : Compilable k b) :
    Compilable k (a.write j b) := by
  have g : Compilable k
      (Code.write .fst (.seq .snd .fst) (.seq .snd .snd) :
        Code (Both (Table ι B) (Both (Addr ι) B)) (Table ι B)) := by
    refine passive (.write .fst (.seq .snd .fst) (.seq .snd .snd)) ?_
    intro K L _ _ _ _ s i x v hx
    have he : x.2.1 = v.2.1 := hx.2.1
    refine ⟨fun t => ?_,le_rfl⟩
    change Rel s i B (Function.update x.1 x.2.1 x.2.2 t) (Function.update v.1 v.2.1 v.2.2 t)
    rw [he]
    by_cases ht : t = v.2.1
    · subst t
      rw [Function.update_self,Function.update_self]
      exact hx.2.2
    · rw [Function.update_of_ne ht, Function.update_of_ne ht]
      exact hx.1 _
  apply ((ha.pair (hj.pair hb)).seq g).congr
  intro L _ _ x
  simp [exec,Code.run,Run.bind,Run.pure,add_assoc,max_assoc]

end Compilable

open Compilable in
theorem compile (k : Kit I) (p : Code A B) : Compilable k p := by
  induction p with
  | arg => exact passive .arg fun _ _ _ _ _ _ _ _ _ _ h => ⟨h,le_rfl⟩
  | fst => exact passive .fst fun _ _ _ _ _ _ _ _ _ _ h => ⟨h.1,le_rfl⟩
  | snd => exact passive .snd fun _ _ _ _ _ _ _ _ _ _ h => ⟨h.2,le_rfl⟩
  | seq p q hp hq => exact hp.seq hq
  | @keep A B C p q hp hq =>
    obtain ⟨p',h⟩ := hp
    obtain ⟨q',g⟩ := hq
    exact ⟨Machine.keep (A := A) (B := B) (C := C) p' q',
      fun K L _ _ _ _ s c hc => (h K L s c hc).keep (g K L s c hc)⟩
  | pair p q hp hq => exact hp.pair hq
  | lit b => exact literal b
  | op o a b h g => exact arithmetic o h g
  | isZero a h => exact h.zero
  | flag b => exact passive (.flag b) fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl,le_rfl⟩
  | @cond A B t p q ht hp hq =>
    obtain ⟨t',a⟩ := ht
    obtain ⟨p',b⟩ := hp
    obtain ⟨q',d⟩ := hq
    exact ⟨Machine.branch (A := A) (B := B) t' p' q',fun K L _ _ _ _ s c hc =>
      Sim.branch (le_trans (by decide) hc.big) (a K L s c hc) (b K L s c hc) (d K L s c hc)⟩
  | number n => exact passive (.number n) fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl,le_rfl⟩
  | plus p q hp hq =>
    have g : Compilable k (Code.plus .fst .snd : Code (Both Index Index) Index) := by
      refine passive (.plus .fst .snd) ?_
      intro K L _ _ _ _ s i x v hx
      have he : x = v := Prod.ext hx.1 hx.2
      subst v
      exact ⟨rfl,le_rfl⟩
    apply ((hp.pair hq).seq g).congr
    intro L _ _ x
    simp [exec,Code.run,Run.bind,Run.pure,add_assoc,max_assoc]
  | minus p q hp hq =>
    have g : Compilable k (Code.minus .fst .snd : Code (Both Index Index) Index) := by
      refine passive (.minus .fst .snd) ?_
      intro K L _ _ _ _ s i x v hx
      have he : x = v := Prod.ext hx.1 hx.2
      subst v
      exact ⟨rfl,le_rfl⟩
    apply ((hp.pair hq).seq g).congr
    intro L _ _ x
    simp [exec,Code.run,Run.bind,Run.pure,add_assoc,max_assoc]
  | le p q hp hq =>
    have g : Compilable k (Code.le .fst .snd : Code (Both Index Index) Flag) := by
      refine passive (.le .fst .snd) ?_
      intro K L _ _ _ _ s i x v hx
      have he : x = v := Prod.ext hx.1 hx.2
      subst v
      exact ⟨rfl,le_rfl⟩
    apply ((hp.pair hq).seq g).congr
    intro L _ _ x
    simp [exec,Code.run,Run.bind,Run.pure,add_assoc,max_assoc]
  | addr i => exact passive (.addr i) fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl,le_rfl⟩
  | @toNat A n p h =>
    have g : Compilable k (Code.toNat .arg : Code (Addr (Fin n)) Index) := by
      refine passive (.toNat .arg) ?_
      intro K L _ _ _ _ s i x v hx
      have he : x = v := hx
      subst v
      exact ⟨rfl,le_rfl⟩
    apply (h.seq g).congr
    intro L _ _ x
    simp [exec,Code.run,Run.bind,Run.pure]
  | @bounded A n p z h =>
    have g : Compilable k (Code.bounded .arg z : Code Index (Addr (Fin n))) := by
      refine passive (.bounded .arg z) ?_
      intro K L _ _ _ _ s i x v hx
      have he : x = v := hx
      subst v
      exact ⟨rfl,le_rfl⟩
    apply (h.seq g).congr
    intro L _ _ x
    simp [exec,Code.run,Run.bind,Run.pure]
    exact ⟨rfl,rfl,rfl⟩
  | read _ _ ha hi => exact ha.read hi
  | write _ _ _ ha hi hx => exact ha.write hi hx
  | @tab A B ι _ p h =>
    choose q hq using h
    exact ⟨Machine.tabulate (A := A) (B := B) q,fun K L _ _ _ _ s c hc =>
      Sim.tabulate hc.big fun j => hq j K L s c hc⟩

end Rank2.Extension
