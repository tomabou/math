import Rank2.Forest.Flow

/-! Elementary composition, branching and charged search for `Flow`. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A B D : Wire} {I : Type*} {J : Type*} {K : Type} {V : I → Wire} {W : J → Wire} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {f f' : Flow A V} {x : A K}
    {h w t u v b : ℕ} {P Q : ∀ i, V i K → ℕ → Prop}
    {R : ∀ j, W j K → ℕ → Prop} {S : B K → Prop}

theorem Before.weaken {α : Type} {r s : Run α} (hr : Before r s w h)
    (hw : w ≤ v) (hh : h ≤ b) : Before r s v b :=
  ⟨hr.val,hr.work.trans (Nat.add_le_add_right hw _),hr.peak.trans (max_le_max hh le_rfl)⟩

theorem Before.cond {f : Bool} {y z : Code A B} {p : Code A Flag}
    (hp : Meets (p.run (height g) a) f w h) :
    Before ((Code.cond p y z).run (height g) a) ((if f then y else z).run (height g) a)
      (w+1) h := by
  have ht := cond_meets (p := y) (q := z) hp
    (show Meets ((if f then y else z).run (height g) a)
        ((if f then y else z).run (height g) a).val
        ((if f then y else z).run (height g) a).work
        ((if f then y else z).run (height g) a).peak from ⟨rfl,le_rfl,le_rfl⟩)
  exact ⟨ht.1,ht.2.1.trans_eq (Nat.add_assoc ..).symm,ht.2.2⟩

namespace Flows

theorem after {p : Code A D} {y : D K} {k : Flow D V}
    (hp : Meets (p.run (height g) a) y w h)
    (hk : Flows g k y (fun i z t => P i z (w+t)) b) :
    Flows g (Flow.after p k) a P (max h b) := by
  intro U B no l x
  obtain ⟨i,z,t,hi,he⟩ := hk U B no l x
  have hs : Meets (Code.snd.run (height g) (x,a)) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets (Code.fst.run (height g) (x,a)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu : Meets ((Code.pair .fst (.seq .snd p)).run (height g) (x,a)) (x,y) w h :=
    (pair_meets ht (seq_meets hs hp)).weaken (by omega) (by omega)
  exact ⟨i,z,w+t,hi,(Before.exact _ hu).trans he⟩

theorem keep {p : Code A D} {y : D K} {k : Flow (Both A D) V}
    (hp : Meets (p.run (height g) a) y w h)
    (hk : Flows g k (a,y) (fun i z t => P i z (w+t)) b) :
    Flows g (Flow.keep p k) a P (max h b) := by
  have ha : Meets (Code.arg.run (height g) a) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact after ((pair_meets ha hp).weaken (by omega : 0+w ≤ w) (by omega : max 0 h ≤ h)) hk

theorem branch {p : Code A Flag} {c : Bool}
    (hp : Meets (p.run (height g) a) c w h)
    (hf : Flows g (if c then f else f') a (fun i z t => P i z (w+1+t)) b) :
    Flows g (Flow.branch p f f') a P (max h b) := by
  intro U B no l x
  have hs : Meets (Code.snd.run (height g) (x,a)) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.seq .snd p).run (height g) (x,a)) c w h :=
    (seq_meets hs hp).weaken (by omega) (by omega)
  obtain ⟨i,z,t,hi,he⟩ := hf U B no l x
  have hu := Before.cond (y := f U B no l) (z := f' U B no l) hb
  rw [show (if c then f U B no l else f' U B no l) =
    (if c then f else f') U B no l by cases c <;> rfl] at hu
  exact ⟨i,z,w+1+t,hi,hu.trans he⟩

theorem zero {p : Code A Scalar} {y : K}
    (hp : Gives g p a y w h)
    (hf : y = 0 → Flows g f a (fun i z t => P i z (w+2+t)) b)
    (hn : y ≠ 0 → Flows g f' a (fun i z t => P i z (w+2+t)) b) :
    Flows g (Flow.branch (.isZero p) f f') a P (max h b) := by
  apply branch hp.test
  by_cases he : y = 0
  · simpa [he] using hf he
  · simpa [he] using hn he


def Taken (F : I → Bool) (l : List I) : Option I → Prop
  | some i => i ∈ l ∧ F i = true
  | none => ∀ i ∈ l, F i = false

theorem first {I : Type} {p : I → Code A Flag} {l : List I} {F : I → Bool}
    (hp : ∀ i ∈ l, Meets ((p i).run (height g) a) (F i) w h) :
    Flows g (Flow.first p l) a
      (fun i z t => Taken F l i ∧ z = a ∧ t = l.length*(w+1)) h := by
  intro U B no k x
  have hs : Meets (Code.snd.run (height g) (x,a)) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  induction l with
  | nil =>
    refine ⟨none,a,0,⟨by simp [Taken],rfl,by simp⟩,rfl,?_,?_⟩
    · exact Nat.le_add_left ..
    · exact le_max_right ..
  | cons i l ih =>
    let r := Flow.first p l U B no k
    have he : Meets ((Code.seq .snd (p i)).run (height g) (x,a)) (F i) w h :=
      (seq_meets hs (hp i (by simp))).weaken (by omega) (by omega)
    have hb := Before.cond (y := k (some i)) (z := r) he
    cases hi : F i
    · rw [hi] at hb
      obtain ⟨j,y,t,⟨hj,hy,ht⟩,hr⟩ := ih
        (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      subst y t
      refine ⟨j,a,_,⟨?_,rfl,rfl⟩,(hb.trans hr).weaken ?_ (by omega)⟩
      · cases j with
        | none => simp [Taken,hi]; exact hj
        | some j => exact ⟨List.mem_cons_of_mem _ hj.1,hj.2⟩
      · rw [List.length_cons,Nat.succ_mul]; omega
    · rw [hi] at hb
      refine ⟨some i,a,_,⟨⟨by simp,hi⟩,rfl,rfl⟩,hb.weaken ?_ le_rfl⟩
      rw [List.length_cons,Nat.succ_mul]; omega

theorem choose {I : Type} {p : I → Code A Flag} {l : List I} {F : I → Bool}
    (hp : ∀ i ∈ l, Meets ((p i).run (height g) a) (F i) w h)
    (hy : ∃ i ∈ l, F i = true) :
    Flows g (Flow.choose p l) a
      (fun i z t => i ∈ l ∧ F i = true ∧ z = a ∧ t = l.length*(w+1)) h := by
  intro U B no k x
  obtain ⟨j,y,t,⟨hj,hy',ht⟩,hr⟩ := first hp U B no (fun r =>
      r.elim (.seq .fst no) k) x
  subst y t
  cases j
  · obtain ⟨i,hi,hf⟩ := hy
    rw [hj i hi] at hf
    contradiction
  · exact ⟨_,a,_,⟨hj.1,hj.2,rfl,rfl⟩,hr⟩

theorem pick {I : Type} {p : I → Code A Flag} {l : List I} (F : I → Prop) [DecidablePred F]
    (hp : ∀ i ∈ l, Meets ((p i).run (height g) a) (decide (F i)) w h)
    (hy : ∃ i ∈ l, F i) :
    Flows g (Flow.choose p l) a
      (fun i z t => i ∈ l ∧ F i ∧ z = a ∧ t = l.length*(w+1)) h :=
  (choose hp (by simpa using hy)).change fun _ _ _ h =>
    ⟨h.1,of_decide_eq_true h.2.1,h.2.2⟩

end Flows
end Rank2.Forest
