import Rank2.Forest.Survey

/-!
# One batch of new exterior requirements
The final chart merge preserves the full old list at the current end
and the new exterior certificates at the other end.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Component Run Code
open scoped Classical

variable {A : Wire} {m n s w d h U : ℕ} {J T K H : Type}
    [Field K] [DecidableEq K] {a : A K} {g : Gauge K} {p : Code A (Point m)}
    {x y : Fin m → K} {L : Capacity} {cost : ℕ → ℕ}
    {P Q : Palette m J T K} {E : Engine d m J}
    {D : Deck m H} {F : Atlas m H} {c : J} {W : Support m}
    {z : Fin d → K} {l : List (Test (Key m J T))} {Z : Code A (Point d)}

theorem Tariff.slide (ht : Tariff m s L cost w) {v : ℕ} (hv : v ≤ 3*s) :
    (v+1)*L.rate ≤ 3*w := by
  have h := Nat.mul_le_mul_left 3 ht.rate
  rw [← Nat.mul_assoc] at h
  exact (Nat.mul_le_mul_right _ (show v+1 ≤ 3*(s+1) by omega)).trans h

theorem Tariff.merge_le (ht : Tariff m s L cost w) {v : ℕ} (hv : v ≤ 3*s) :
    blendW L v U ≤ 11*w := by
  have h₀ : L.tax U ≤ w := (min_le_right ..).trans ht.merge
  have h₁ := ht.slide hv
  have h₂ : L.rate ≤ (v+1)*L.rate := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₃ := ht.rate
  rw [Nat.succ_mul] at h₃
  unfold blendW
  omega

theorem Tariff.variation (ht : Tariff m s L cost w) {v : ℕ} (hv : v ≤ 3*s) (n : ℕ) :
    Secant.cost L n n v ≤ 36000*(n+n+1)*w := by
  have h₁ := Nat.mul_le_mul_left (12000*(n+n+1)) (ht.slide hv)
  have h₂ := Nat.mul_le_mul_left (12000*(n+n+1)) (Nat.le_add_right (v*L.rate) L.rate)
  unfold Secant.cost
  rw [Nat.mul_assoc]
  rw [Nat.succ_mul v L.rate] at h₁
  refine h₂.trans (h₁.trans_eq ?_)
  ring

variable [Fintype H] [Online.Address H] [Fintype J] {f : Report m H} {G : Bunch f}

def grow (hd : 15 ≤ d) (c : J) (E : Engine d m J) (n U : ℕ)
    (Z : Code A (Point d)) (D : Deck m H) (l : List (Test (Key m J T)))
    (p : Code A (Point m)) (G : Bunch f)
    (q : Desk A m J T (count (G.node D.scope).area)) :
    Flow A (fun _ : Deck m H => Point m) :=
  let N := G.node D.scope
  .keep (q.slide (points N.area) p (E.jump _))
    (((solve hd E T c n n _ _ N (.seq .fst Z) (q.pull .fst) q.landed).save .fst).bind
      fun u => .send (D.add G u) (Desk.blend E (.seq .fst Z) N.area U (q.pull .fst)
        (D.rules c l) (ruleList c u) (.seq .fst p) .snd))

def growW (n w : ℕ) := 3*w + (36000*(n+n+1)*w + 11*w)

theorem grow_ok {q : Desk A m J T (count (G.node D.scope).area)}
    (hd : 15 ≤ d) (hE : Rated E L) (hL : Limits L h) (ht : Tariff m s L cost w)
    (hq : Loaded g L (n+2) q a P x (points (G.node D.scope).area))
    (hp : Cost g p a y 0 L.height) (hz : Alphabet g L Z a z) (hx : Stage.Bounded g h x)
    (hv : Preserve F c P l) (hu : Current F c g h z P x W l s D y)
    (ha : Aligned P x Q y) (hf : ∀ i, Lists F D.scope c P Q i (f i))
    (hs : G.keep.card = s) (hn : m ≤ 2^n) (hU : U = L.length)
    (hw : weight l + 653*m ≤ U) :
    Arrives g (grow hd c E n U Z D l p G q) a (fun D' t => Current F c g h z P x W l (4*s) D' t ∧ s ≤ D'.records.card)
      (growW n w) L.peak := by
  let N := G.node D.scope
  have hc : s ≤ m := by
    rw [←hs]
    exact (Finset.card_le_univ _).trans (hv.cover.bound.trans (Charge.count_le _))
  have hsz : N.mass ≤ 3*s := by
    have he := G.mass D.scope
    have hj := hu.deck.width
    unfold N
    omega
  have hlen := ht.length
  have he := N.width.trans hsz
  have hi := ht.size _ (Charge.count_le _) he
  have hx' : h ≤ L.point := by have := hL.room; omega
  have hm := (hu.offers hx').mono N.ax
  obtain ⟨j,hj,hr⟩ := hq.slide hE hi hp hm.bounded ha hm.scope.range
  have h₀ := hq.before (D := Landing m (count N.area) J) j
  have h₁ := hz.before (D := Landing m (count N.area) J) j
  have h₂ := G.diff hv.cover hu.deck.inside hf hv.start (hu.stand hv ha) ha hu.offer.scope
  have hv' := solve_ok (n := n) hd hE hL K g _ _ N _ _ _ _ P Q x y z h₁
    (h₀.reduce (Nat.le_succ _)) hr hx hu.offer.bounded h₂ hi (by omega)
    ((Charge.count_le _).trans hn) (by rw [Fintype.card_coe,hs]; exact hc.trans hn)
  have hp' := Arrives.save (p := .fst)
    (hv'.weaken (ht.variation hsz n) le_rfl)
    (show Meets (Code.fst.run (height g) (a,j)) a 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
  refine (Arrives.keep (v := 36000*(n+n+1)*w+11*w) (b := L.peak)
    (hj.weaken (ht.slide he) le_rfl) ?_).weaken le_rfl (by omega)
  refine (Arrives.bind (v := 11*w) (b := L.peak) hp' ?_).weaken le_rfl (by omega)
  rintro u ⟨a',t⟩ ⟨rfl,hu'⟩
  have hh := hq.before (D := Point m) t
  have hz' := hz.before (D := Point m) t
  have hl : weight (D.rules c l) ≤ U := by
    have := D.rules_weight c l
    have := hu.deck.length
    omega
  have hk : weight (ruleList (T := T) c u) ≤ U := by
    have he' := rules_weight (T := T) c u
    rw [Fintype.card_coe] at he'
    omega
  have hf' : Cost g (.snd : Code (Both A (Point m)) _) (a',t) t 0 L.height :=
    Cost.snd a' (fun i => (hu'.offer.bounded i).trans hE.point_le)
  obtain ⟨b,hb,he'⟩ := hh.blend hE hz' hi (show count N.area ≤ U by omega) hU.le hl hk hm hu'.offer
    (refBefore hp t) hf'
  exact Arrives.send (hb.weaken (ht.merge_le he) le_rfl)
    ⟨hu.grow hv hf hs hu'.correct hx (fun i => (hz.grid.2 i).trans hL.low) he',
      hs.symm.le.trans (D.add_count G u)⟩

end Rank2.Forest.Retry
