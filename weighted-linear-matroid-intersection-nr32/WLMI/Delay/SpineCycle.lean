import WLMI.Delay.SpineOpen

/-! # Iteration with a stop test and an amortized time inequality -/
noncomputable section
namespace WLMI.LV.Jet
open Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {a b k l e d s t u v : ℕ}
    {x y : X} {c : X → Bool} (A : Build K c a) (p : Jet K X X) {P : X → Prop}

def iterate : ℕ → Jet K X X
  | 0 => plain (atom .copy)
  | k+1 => branch A (plain (atom .copy)) (p.link (iterate k))

@[simp] theorem cost_iterate (k : ℕ) :
    (iterate A p k).cost = 1+k*(p.cost+3) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => simp only [iterate,cost_branch,cost_link,cost_plain,ih,Nat.succ_mul]; omega

theorem stop (hc : c x = true) (hx : P x) (ht : a+10 ≤ t) :
    (iterate A p (k+1)).Gives l x e t P := by
  rw [iterate]
  apply Gives.loosen (a:=a+7+(1+2)) (e:=e) _ (by omega) le_rfl
  apply branch_ok
  rw [ite_eq_left hc]
  exact plain_ok _ _ hx

theorem more (hc : ¬c x = true) (hs : p.Does l x e (fun y' u => y' = y ∧ u+b ≤ s))
    (hh : (iterate A p k).Gives l y d (t+b) P) (ht : a+14+s+t ≤ u) :
    (iterate A p (k+1)).Gives l x (e+d) u P := by
  rw [iterate]
  apply Gives.loosen (a:=a+7+(s+t+7)) (e:=e+d) _ (by omega) le_rfl
  apply branch_ok
  rw [ite_eq_right hc]
  apply Does.link hs
  rintro _ z ⟨rfl,hz⟩
  apply Does.weaken hh
  rintro y' t' ⟨hy,ht'⟩
  exact ⟨hy,by omega⟩

end WLMI.LV.Jet

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable {N b : ℕ} {y : LocalDesk K n} {u : Wt (n+n)} {s : Finset (Fin (n+n))}
  (G : Three.Gear n N h k) (H : Fast.TreeCost K (Fin n) n a b)
  (J : Kit K n h) (M : Motor K n r h l)

def cycleTime (n r h l k : ℕ) := beforeTime n r h l k+afterTime n r h l+7
def cycleRisk (n N : ℕ) := Portal.error n N+bad n

def turn : Jet K (Data K n r) (Data K n r) :=
  (before G J r l).link (after J M)

theorem turn_ok (hy : Holds P y) (ho : Ordered (front (view A)) (partition K n) u y.cfg)
    (hw : Grid u) (hc : Common (front (view A)) (partition K n) s) (hf : s.card = n)
    (hd : 0 < defect y.cfg.tab) (hr : defect y.cfg.tab ≤ r) :
    ∃ v : LocalDesk K n, Holds P v ∧ cycle H u y.cfg = v.cfg ∧
    (turn G J M).Does l (store u P y) (cycleRisk n N)
      (fun x t => x = store u P v ∧ t + fund M v.1.A ≤
        cycleTime n r h l k + changes H u y.cfg*perPivot M + fund M y.1.A) := by
  obtain ⟨v,hv,he,hh⟩ := after_ok H J M hy ho hw hc hf hd hr
  refine ⟨v,hv,he,?_⟩
  apply Jet.Does.link (before_ok (l:=l) G H J hy ho hc hf hd hr)
  rintro ⟨_,_⟩ t ⟨⟨rfl,rfl⟩,ht⟩
  apply Jet.Does.weaken hh
  rintro z b ⟨hz,hb⟩
  exact ⟨hz,by unfold cycleTime; omega⟩

def doneTest (x : Data K n r) := Reduce.every (fun i => !(decide (x.2.2.1.2.1.1.1 i = none)))
def doneTestTime (n : ℕ) := 10+100*n

def doneTestCode : Build K (fun x : Data K n r => doneTest x) (doneTestTime n) := by
  apply Build.limit
  · unfold doneTest; apply Reduce.everyCode; chrom
  · unfold doneTestTime; norm_num; omega

theorem doneTest_iff (ho : Ordered D (partition K n) u y.cfg) (P : Panel K n r) :
    doneTest (store u P y) = true ↔ defect y.cfg.tab = 0 := by
  have ha := ho.closed.valid.ba
  have hc := ho.closed.valid.common.1.card_le
  have he : doneTest (store u P y) = true ↔ Offer.full y.cfg.tab.1.2 := by
    unfold doneTest; rw [Reduce.every_true]; simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    rfl
  rw [he,Offer.full_iff ha]
  change _ = _ ↔ n - (picked y.cfg.1.1.1.2).card = 0
  omega

end WLMI.Spine
