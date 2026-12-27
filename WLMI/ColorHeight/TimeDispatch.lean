import WLMI.ColorHeight.TimeLoop

/-! # Uniform dispatch cost from the actual stack length -/
noncomputable section
namespace WLMI.ThreadBits.Digits.Frames
open Model Layer Sparse
variable {K X Y : Type} [Field K] [DecidableEq K] {n r a b t i j : ℕ}

abbrev Work (Y : Type) (r n : ℕ) := Y × ℕ × Mode r n
abbrev Reply (Y : Type) (r n : ℕ) := Work Y r n ⊕ Y
abbrev Msg (X Y : Type) (r n : ℕ) := (X × Y × ℕ) × Ticket r n
abbrev StackIn (X Y : Type) (r n : ℕ) := X × Stack r n × Y
abbrev First (X Y : Type) (r n : ℕ) :=
  Msg X Y r n × (Ask r n ⊕ ((Fin n × Ask r n) ⊕ Stack r n))
abbrev Second (X Y : Type) (r n : ℕ) :=
  First X Y r n × ((Fin n × Ask r n) ⊕ Stack r n)

def limit (i : ℕ) (y : Work Y r n) := mass y.2.2 ≤ i

def cost (a b t i : ℕ) := 1000+a+b+i*(t+3)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem dispatch
    (left : Y → Fin r → ℕ → Y) (right : Y → Fin n → ℕ → Y)
    {gf : Msg X Y r n × Option (Mode r n) → Reply Y r n}
    (go : Build K gf 100)
    (hgo : ∀ z u, gf (z,u) =
      match u with
      | none => (Sum.inr z.1.2.1 : Reply Y r n)
      | some m => Sum.inl (z.1.2.1,z.1.2.2,m))
    (miss : Build K (fun z : First X Y r n × Ask r n =>
      (Sum.inl (left z.1.1.1.2.1 z.2.1 z.1.1.1.2.2,
        z.1.1.1.2.2+1,resumeAt z.2.2) : Reply Y r n)) (200+a))
    (skip : Build K (fun z : Second X Y r n × Fin n × Ask r n =>
      (Sum.inl (right z.1.1.1.1.2.1 z.2.1 z.1.1.1.1.2.2,
        z.1.1.1.1.2.2+1,Option.some z.2.2) : Reply Y r n)) (200+b))
    (get : Build K (fun z : Second X Y r n × Stack r n =>
      (z.1.1.1.1.1,z.2,z.1.1.1.1.2.1)) 50)
    (put : Build K (fun z : Second X Y r n × Stack r n =>
      (z.1.1.1.1.2.2,(none : Mode r n))) 50)
    (undo : Cmd K (StackIn X Y r n) Y)
    (hu : ∀ s, (undo.run s).2 ≤ 6+s.2.1.length*(t+3))
    (x : Msg X Y r n) (hx : load x.2 ≤ i) :
    let f : Cmd K (Msg X Y r n) (Reply Y r n) :=
      .sum (.atom .snd) go.program
        (.sum (.atom .snd) miss.program
          (.sum (.atom .snd) skip.program
            (.seq (.pair (.seq get.program undo) put.program) (.atom .left))))
    (f.run x).2 ≤ cost a b t i ∧ Again (limit i) (f.run x).1 := by
  obtain ⟨z,e⟩ := x
  rcases e with (u|v|w|s)
  · have ⟨he,ht⟩ := go.spec ((z,.inl u),u)
    simp only [Cmd.run,Atom.ticks,addCost,he,hgo]
    refine ⟨by unfold cost; omega,?_⟩
    cases u <;> simp_all only [load,Again,limit]
  · have ⟨he,ht⟩ := miss.spec (((z,.inr (.inl v)),.inl v),v)
    simp only [Cmd.run,Atom.ticks,addCost,he]
    exact ⟨by unfold cost; omega,(resume v.2).trans hx⟩
  · have ⟨he,ht⟩ := skip.spec ((((z,.inr (.inr (.inl w))),.inr (.inl w)),.inl w),w)
    simp only [Cmd.run,Atom.ticks,addCost,he]
    exact ⟨by unfold cost; omega,hx⟩
  · let d : Second X Y r n × Stack r n :=
      ((((z,.inr (.inr (.inr s))),.inr (.inr s)),.inr s),s)
    have ⟨he,ht⟩ := get.spec d
    have ⟨hf,ht'⟩ := put.spec d
    have hs := hu (z.1,s,z.2.1)
    have hi := Nat.mul_le_mul_right (t+3) (show s.length ≤ i from hx)
    dsimp only [d] at he ht hf ht' hs
    simp only [Cmd.run,Atom.ticks,addCost,he,hf]
    exact ⟨by unfold cost; omega,Nat.zero_le _⟩

theorem undo {p : Cmd K (StackIn X Y r n × Triple r n × Stack r n × Y) Y}
    (hp : Ticks p t) (s : StackIn X Y r n) :
    let u : Cmd K (StackIn X Y r n) Y :=
      .unwind (.seq (.atom .snd) (.atom .fst)) (.seq (.atom .snd) (.atom .snd)) p
    (u.run s).2 ≤ 6+s.2.1.length*(t+3) := by
  simp only [Cmd.run,Atom.ticks,addCost]
  have := unwind_bound (fun x xs y => p.run (s,x,xs,y))
    (fun x xs y => hp _) s.2.1 s.2.2
  exact (Nat.add_le_add_left this 5).trans (by omega)


theorem rounds {D R : Type} {m : ℕ}
    {p : Cmd K D (Work Y r n)}
    {c d : ℕ} {f : R → Msg X Y r n}
    (hp : Ticks p a) (h₀ : ∀ z, mass (p.run z).1.2.2 = 0)
    {w : Cmd K (D × Work Y r n) R} (hw : Ticks w c)
    (ask : Build K f b)
    (hf : ∀ y, load (f (w.run y).1).2 ≤ mass y.2.2.2 + 1)
    {g : Cmd K (Msg X Y r n) (Reply Y r n)}
    (hg : ∀ i, i ≤ m → ∀ x : Msg X Y r n, load x.2 ≤ i →
      (g.run x).2 ≤ d ∧ Again (limit i) (g.run x).1) :
    Ticks (.repeatUntil m p (.seq w (.seq ask.program g))) (a+1+(1+m*(c+(b+d)+3))) := by
  apply Ticks.loopI limit hp
  · intro z
    exact (h₀ z).le
  intro x i hi y hy
  obtain ⟨hy',ht⟩ := ask.spec (w.run (x,y)).1
  have ⟨hv,hu⟩ := hg (i+1) hi (f (w.run (x,y)).1) ((hf _).trans (Nat.add_le_add_right hy 1))
  simp only [Cmd.run,addCost,hy']
  exact ⟨Nat.add_le_add (hw _) (Nat.add_le_add ht hv),hu⟩

theorem cost_le (a b t : ℕ) (h : i ≤ j) : cost a b t i ≤ cost a b t j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

end WLMI.ThreadBits.Digits.Frames
