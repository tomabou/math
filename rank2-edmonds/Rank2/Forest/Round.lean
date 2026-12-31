import Rank2.Forest.Repeat

/-!
# A complete round
At most two calls materialize strips, each on at most three times
the current scale. The first call only serves the remote comparison.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Component Run Code
open scoped Classical

inductive Trial (m : ℕ) (H : Type)
  | commit (changes : Finset H)
  | again (deck : Deck m H)

variable {A : Wire} {m n s w d h U : ℕ} {J T K H : Type}
    [Field K] [DecidableEq K] {a : A K} {g : Gauge K} {p : Code A (Point m)}
    {x y : Fin m → K} {L : Capacity} {cost : ℕ → ℕ}
    {P Q : Palette m J T K} {E : Engine d m J}
    {q : Depot A m J T} {D : Deck m H} {F : Atlas m H} {c : J} {W : Support m}
    {z : Fin d → K} {l : List (Test (Key m J T))} {Z : Code A (Point d)}
    [Fintype H] [Online.Address H] [Fintype J]

def Answer (F : Atlas m H) (c : J) (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (P : Palette m J T K) (x : Fin m → K) (W : Support m)
    (l : List (Test (Key m J T))) (s : ℕ) (D : Deck m H) :
    Trial m H → (Fin m → K) → Prop
  | .commit changes => Accepted F c g h z P x W l s D changes
  | .again D' => fun t => Current F c g h z P x W l (4*s) D' t ∧ s ≤ D'.records.card

def round (hd : 15 ≤ d) (F : Atlas m H) (c : J) (E : Engine d m J) (n U s : ℕ)
    (Z : Code A (Point d)) (q : Depot A m J T) (D : Deck m H) (l : List (Test (Key m J T)))
    (p : Code A (Point m)) : Flow A (fun _ : Trial m H => Point m) :=
  (survey F c E q D p).bind fun f =>
  (takeMany f.1 s).bind fun
    | none => .send (.commit f.2) p
    | some G =>
      let B := (G.node D.scope).area
      .keep (q.showAt B)
        ((grow hd c E n U (.seq .fst Z) D l (.seq .fst p) G (q.openAt B)).bind fun D' =>
          .send (.again D') .arg)

def roundW (n w : ℕ) := 4*w + (w + (w + growW n w))

theorem round_ok (hd : 15 ≤ d) (hE : Rated E L) (hL : Limits L h)
    (ht : Tariff m s L cost w) (hq : Stock g L (n+2) q a P x cost)
    (hp : Cost g p a y 0 L.height) (hz : Alphabet g L Z a z) (hx : Stage.Bounded g h x)
    (hv : Preserve F c P l) (hu : Current F c g h z P x W l s D y)
    (hn : m ≤ 2^n) (hU : U = L.length) (hw : weight l + 653*m ≤ U) :
    Arrives g (round hd F c E n U s Z q D l p) a (Answer F c g h z P x W l s D)
      (roundW n w) L.peak := by
  obtain ⟨Q,ha,_⟩ := hu.offer.endpoint
  have hv' := surveyed hE hL ht hq hp hv hu ha
  refine (Arrives.bind (v:=w+(w+growW n w)) (b:=L.peak) hv' ?_).weaken le_rfl (by omega)
  rintro ⟨f,t⟩ a' ⟨⟨hf,ht'⟩,ha'⟩
  subst a'
  have hh : Fintype.card H ≤ m := hv.cover.bound.trans (Charge.count_le _)
  have hc : 8*Fintype.card H+4 ≤ w := by
    have := ht.units
    have := ht.minimal hL
    omega
  refine (Arrives.bind (v:=w+growW n w) (b:=L.peak)
    ((takeMany_ok g a f s).weaken hc le_rfl) ?_).weaken le_rfl (by omega)
  rintro (_|G) _ ⟨he,rfl⟩
  · change t = touched F D.scope ∪ varied f at ht'
    subst t
    exact Arrives.send (hp.run.weaken (Nat.zero_le _) hE.height_le) (hu.accept hv ha hf he)
  · let B := (G.node D.scope).area
    change G.keep.card = s at he
    have hl : count B ≤ L.size := by
      apply ht.size _ (Charge.count_le _)
      apply (G.node D.scope).width.trans
      rw [G.mass,he]
      have := hu.deck.width
      omega
    let t := strips P (points B)
    have hh := grow_ok hd hE hL ht (hq.loaded B) (refBefore hp t)
      (hz.before (D := Strips m (count B) J) t) hx hv hu ha hf he hn hU hw
    have hj := (hq.ready.get B).weaken (ht.desk _ hl) hE.height_le
    refine (Arrives.keep (v := growW n w) (b := L.peak) hj ?_).weaken le_rfl (by omega)
    refine (Arrives.bind (v := 0) (b := 0) hh ?_).weaken (by omega) (by omega)
    exact fun D' u ht => Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ht

end Rank2.Forest.Retry
