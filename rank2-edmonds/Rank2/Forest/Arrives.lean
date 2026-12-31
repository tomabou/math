import Rank2.Forest.FlowRules

/-! Fragments with a fixed work budget and labelled postcondition. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A B D : Wire} {I : Type*} {J : Type*} {K : Type} {V : I → Wire} {W : J → Wire} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {f f' : Flow A V} {h w t u v b : ℕ}
    {P Q : ∀ i, V i K → Prop} {R : ∀ j, W j K → Prop} {S : B K → Prop}

def Arrives (g : Gauge K) (f : Flow A V) (a : A K) (P : ∀ i, V i K → Prop) (w h : ℕ) :=
  Flows g f a (fun i y t => P i y ∧ t ≤ w) h

namespace Arrives

theorem change (hf : Arrives g f a P w h) (hp : ∀ i y, P i y → Q i y) :
    Arrives g f a Q w h :=
  Flows.change hf fun _ _ _ h => ⟨hp _ _ h.1,h.2⟩

theorem weaken (hf : Arrives g f a P w h) (hw : w ≤ v) (hh : h ≤ b) :
    Arrives g f a P v b :=
  (Flows.weaken hf hh).change fun _ _ _ h => ⟨h.1,h.2.trans hw⟩

theorem send {i : I} {p : Code A (V i)} {y : V i K}
    (he : Meets (p.run (height g) a) y w h) (hp : P i y) :
    Arrives g (Flow.send i p) a P w h :=
  Flows.send he ⟨hp,le_rfl⟩

theorem label {P : I → A K → Prop} {i : I} (hp : P i a) :
    Arrives g (Flow.label i) a P w h := Flows.label ⟨hp,Nat.zero_le _⟩

theorem bind {l : ∀ i, Flow (V i) W}
    (hf : Arrives g f a P w h)
    (hl : ∀ i y, P i y → Arrives g (l i) y R v b) :
    Arrives g (f.bind l) a R (w+v) (max h b) :=
  Flows.bind hf fun i y _ he => Flows.change (hl i y he.1) fun _ _ _ hr =>
    ⟨hr.1,Nat.add_le_add he.2 hr.2⟩

theorem bind_right {l : ∀ i, Flow (V i) W}
    (hf : Arrives g f a P w h) (hw : w+v ≤ t) (hh : max h b ≤ u)
    (hl : ∀ i y, P i y → Arrives g (l i) y R v b) :
    Arrives g (f.bind l) a R t u :=
  (hf.bind hl).weaken hw hh

theorem after {p : Code A D} {y : D K} {k : Flow D V}
    (hp : Meets (p.run (height g) a) y w h)
    (hk : Arrives g k y P v b) :
    Arrives g (Flow.after p k) a P (w+v) (max h b) :=
  Flows.after hp (Flows.change hk fun _ _ _ hr => ⟨hr.1,Nat.add_le_add_left hr.2 _⟩)

theorem keep {p : Code A D} {y : D K} {k : Flow (Both A D) V}
    (hp : Meets (p.run (height g) a) y w h)
    (hk : Arrives g k (a,y) P v b) :
    Arrives g (Flow.keep p k) a P (w+v) (max h b) :=
  Flows.keep hp (Flows.change hk fun _ _ _ hr => ⟨hr.1,Nat.add_le_add_left hr.2 _⟩)

theorem run {p : Code A D} {T : D K → Prop} {k : Flow (Both A D) V}
    (hp : Runs g p a T w h)
    (hk : ∀ y, T y → Arrives g k (a,y) P v b) :
    Arrives g (Flow.keep p k) a P (w+v) (max h b) := by
  obtain ⟨y,he,hy⟩ := hp
  exact keep he (hk _ hy)

theorem zero {p : Code A Scalar} {y : K}
    (hp : Gives g p a y w h)
    (hf : y = 0 → Arrives g f a P v b)
    (hn : y ≠ 0 → Arrives g f' a P v b) :
    Arrives g (Flow.branch (.isZero p) f f') a P (w+2+v) (max h b) :=
  Flows.zero hp (fun he => Flows.change (hf he) fun _ _ _ hr =>
    ⟨hr.1,Nat.add_le_add_left hr.2 _⟩) (fun he => Flows.change (hn he) fun _ _ _ hr =>
    ⟨hr.1,Nat.add_le_add_left hr.2 _⟩)

theorem pick {I : Type} {p : I → Code A Flag} {l : List I} (F : I → Prop) [DecidablePred F]
    (hp : ∀ i ∈ l, Meets ((p i).run (height g) a) (decide (F i)) w h)
    (hy : ∃ i ∈ l, F i) :
    Arrives g (Flow.choose p l) a
      (fun i z => i ∈ l ∧ F i ∧ z = a) (l.length*(w+1)) h :=
  (Flows.pick F hp hy).change fun _ _ _ h =>
    ⟨⟨h.1,h.2.1,h.2.2.1⟩,le_of_eq h.2.2.2⟩

theorem first {I : Type} {p : I → Code A Flag} {l : List I} {F : I → Bool}
    (hp : ∀ i ∈ l, Meets ((p i).run (height g) a) (F i) w h) :
    Arrives g (Flow.first p l) a
      (fun i z => Flows.Taken F l i ∧ z = a) (l.length*(w+1)) h :=
  (Flows.first hp).change fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,le_of_eq h.2.2⟩

theorem finish {no : Code D B} {k : ∀ i, Code (Both D (V i)) B} {x : D K}
    (hf : Arrives g f a P w h)
    (hk : ∀ i y, P i y → Runs g (k i) (x,y) S v b) :
    Runs g (f D B no k) (x,a) S (w+v) (max h b) :=
  Flows.finish hf fun i y _ hh => ⟨v,Nat.add_le_add_right hh.2 _,hk i y hh.1⟩

end Arrives
end Rank2.Forest
