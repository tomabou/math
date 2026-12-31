import Rank2.Forest.Collected

/-! Branches preserving the original register file. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A : Wire} {I J K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {w v b h : ℕ} {P : I → Prop} {f r : Select A I}
    {p : Code A Flag} {e : Bool} {l : List J} {q : J → Code A Flag}

theorem Selects.branch (hp : Meets (p.run (height g) a) e w h)
    (hf : Selects g (if e then f else r) a P v b) :
    Selects g (Flow.branch p f r) a P (w+1+v) (max h b) :=
  Flows.branch hp (Flows.change hf fun _ _ _ hr => ⟨hr.1,Nat.add_le_add_left hr.2 _⟩)

theorem Selects.cond {F : Prop} [Decidable F]
    (hp : Meets (p.run (height g) a) (decide F) w h)
    (hf : F → Selects g f a P v b) (hr : ¬F → Selects g r a P v b) :
    Selects g (Flow.branch p f r) a P (w+1+v) (max h b) := by
  apply branch hp
  by_cases he : F
  · simpa [he] using hf he
  · simpa [he] using hr he

theorem Selects.zero {p : Code A Scalar} {x : K}
    (hp : Gives g p a x w h)
    (hf : x = 0 → Selects g f a P v b) (hr : x ≠ 0 → Selects g r a P v b) :
    Selects g (Flow.branch (.isZero p) f r) a P (w+2+v) (max h b) :=
  cond hp.test hf hr

theorem Selects.pick (F : J → Prop) [DecidablePred F]
    (hp : ∀ i ∈ l, Meets ((q i).run (height g) a) (decide (F i)) w h)
    (hy : ∃ i ∈ l, F i) :
    Selects g (Flow.choose q l) a (fun i => i ∈ l ∧ F i) (l.length*(w+1)) h :=
  (Arrives.pick F hp hy).change fun _ _ hh => ⟨⟨hh.1,hh.2.1⟩,hh.2.2⟩

theorem Selects.first {F : J → Bool}
    (hp : ∀ i ∈ l, Meets ((q i).run (height g) a) (F i) w h) :
    Selects g (Flow.first q l) a (Flows.Taken F l) (l.length*(w+1)) h :=
  Arrives.first hp

end Rank2.Forest
