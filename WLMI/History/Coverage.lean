import WLMI.History.Loops

/-! # Coverage of every completed instruction, including alarm prefixes -/

noncomputable section
namespace WLMI.History
open Twin

variable {σ : Type} {P : Policy σ} {s : σ} {x : V} {c : Twin.Tree}

theorem preserve (hc : Static P c) (hx : P.Good s x) :
    Valid P P.Good s (observe c x) := by
  induction c generalizing s x with
  | atom a =>
    rw [observe]
    apply Valid.pay
    rw [Valid]
    refine ⟨hx,fun hs => ?_⟩
    obtain ⟨t,ht,hg⟩ := P.step hx hs
    exact ⟨t,ht,hg,hg⟩
  | seq c d ih id =>
    rw [Static] at hc
    rw [observe]
    exact (ih hc.1 hx).bind (fun _ h => id hc.2 h)
  | pair c d ih id =>
    rw [Static] at hc
    rw [observe]
    apply Valid.bind (ih hc.1 hx)
    intro t m y ht hy
    apply Valid.bind (id hc.2 (P.mono ht hx))
    intro u k z hu hz
    exact P.prod (P.mono hu hy) hz
  | branch c a b ih ia ib =>
    rw [Static] at hc
    rw [observe]
    apply Valid.bind (ih hc.1 hx)
    intro t m y ht _
    apply Valid.pay
    split
    · exact ia hc.2.1 (P.mono ht hx)
    · exact ib hc.2.2 (P.mono ht hx)
  | option c a b ih ia ib =>
    rw [Static] at hc
    rw [observe]
    apply Valid.bind (ih hc.1 hx)
    intro t m y ht hy
    apply Valid.pay
    split
    · exact ia hc.2.1 (P.mono ht hx)
    · next z hz => exact ib hc.2.2 (P.prod (P.mono ht hx) (P.some hy hz))
  | sum c a b ih ia ib =>
    rw [Static] at hc
    rw [observe]
    apply Valid.bind (ih hc.1 hx)
    intro t m y ht hy
    apply Valid.pay
    split
    · next z hz => exact ia hc.2.1 (P.prod (P.mono ht hx) (P.inl hy hz))
    · next z hz => exact ib hc.2.2 (P.prod (P.mono ht hx) (P.inr hy hz))
  | table n c ih =>
    rw [Static] at hc
    rw [observe]
    refine Valid.bind (Valid.fill ?_) ?_
    · intro t m ht i
      exact ih hc.2 (P.prod (P.mono ht hx) (P.nat hc.1 i.isLt))
    · intro t m ys ht hy
      exact P.array hy
  | stream n a c ia ih =>
    rw [Static] at hc
    rw [observe]
    apply Valid.bind (ia hc.2.1 hx)
    intro t m y ht hy
    apply Valid.pay
    refine Valid.bind (Valid.stream n hy ?_) ?_
    · intro u k z hu hz
      apply Valid.bind (ih hc.2.2 (P.prod (P.mono (P.trans ht hu) hx) hz))
      intro w l p hw hp
      exact And.intro (P.fst hp) (P.snd hp)
    · intro u k ys hu hys
      exact P.array hys
  | fold n a c ia ih =>
    rw [Static] at hc
    rw [observe, Journal.fold]
    apply Valid.pay
    apply Valid.bind (ia hc.2.1 hx)
    intro t m y ht hy
    apply Valid.countdown _ _ hy
    intro u k z hu hz i
    exact ih hc.2.2 (P.prod (P.mono (P.trans ht hu) hx) (P.prod (P.nat hc.1 i.isLt) hz))
  | unwind a b c ia ib ih =>
    rw [Static] at hc
    rw [observe]
    apply Valid.bind (ia hc.1 hx)
    intro t m y ht hy
    apply Valid.bind (ib hc.2.1 (P.mono ht hx))
    intro u k z hu hz
    apply Valid.pay
    apply Valid.unwind (P.items (P.mono hu hy)) hz
    intro s' l v w ws he hv hw hws
    exact ih hc.2.2 (P.prod (P.mono (P.trans (P.trans ht hu) he) hx)
      (P.prod hw (P.prod (P.stack hws) hv)))
  | repeatUntil n a c ia ih =>
    rw [Static] at hc
    rw [observe]
    apply Valid.bind (ia hc.2.1 hx)
    intro t m y ht hy
    apply Valid.pay
    refine Valid.bind (Valid.repeatLog n hy ?_) ?_
    · intro u k z hu hz
      apply Valid.bind (ih hc.2.2 (P.prod (P.mono (P.trans ht hu) hx) hz))
      intro w l p hw hp
      rw [Valid]
      cases h : p.out with
      | inl => exact P.inl hp h
      | inr => exact P.inr hp h
    · intro u k z hu hz
      exact Valid.ofOption hz
  | alarm n c ih =>
    rw [Static] at hc
    rw [observe]
    apply Valid.pay
    exact ((ih hc.2 hx).watch n).bind (fun _ h => Valid.ofOption h)

/-- A single terminal resource bound simultaneously covers every argument and
result in the actual journal and the final value of the original interpreter. -/
theorem coverage (hc : Static P c) (hx : P.Good s x)
    (hs : Checked P (observe c x).events) :
    ∃ t, P.Ext s (c.schedule x).eval.2 t ∧ Recorded P t (observe c x).events ∧
      P.Good t (c.schedule x).eval.1 := by
  obtain ⟨t,ht,hr,ho⟩ := (preserve hc hx).collect hs
  have hl := (observe c x).length_le
  rw [erase_observe] at ho hl
  exact ⟨t,P.more ht hl,hr,ho⟩

end WLMI.History
