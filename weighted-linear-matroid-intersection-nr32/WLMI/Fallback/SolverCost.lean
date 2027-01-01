import WLMI.Fallback.Costs

/-! # Costs of the column scan and the row scan -/
noncomputable section
namespace WLMI.Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {r n a b c : ℕ}

def locator : Build K (fun z : Lab r n × Fin n => locate z.1 z.2) (15+r*300) := by
  apply limit
  · unfold locate
    apply mapO
    · apply scanCode
      scalar
    · scalar
  · norm_num; omega

def offerACode : Build K (fun z : Tab K r n × Wt r × Dist r × Fin n × Fin r =>
    offerA z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) 300 := by
  apply limit
  · unfold offerA
    apply Build.cond
    · scalar
    · scalar
    · apply mapO <;> scalar
  · decide

def offerBCode : Build K (fun z : Tab K r n × Wt n × Wt r × (Fin n → Cand (Fin r)) ×
    Fin r × Fin n => offerB z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) 400 := by
  apply limit
  · unfold offerB
    apply Build.cond
    · scalar
    · scalar
    · apply mapO <;> scalar
  · decide

def colCode : Build K (fun z : Tab K r n × Wt r × Dist r =>
    atColumn z.1 z.2.1 z.2.2) (1+n*(6+r*500)) := by
  apply limit
  · apply table
    unfold atColumn
    apply scanCode
    apply Build.seq (q := offerACode)
      (f := fun z : ((Tab K r n × Wt r × Dist r) × Fin n) × Fin r =>
        (z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.1.2,z.2))
    scalar
  · ring_nf; gcongr; decide

abbrev RowIn (K : Type) (r n : ℕ) :=
  Tab K r n × Wt n × Wt r × Dist r × (Fin n → Cand (Fin r))

def rowCode : Build K (fun z : RowIn K r n =>
    scan (atRow z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)) (3+r*(170+n*650)) := by
  apply limit
  · apply scanCode
    unfold atRow
    apply Build.cond
    · scalar
    · apply scanCode
      apply Build.seq (q := offerBCode)
        (f := fun z : (RowIn K r n × Fin r) × Fin n =>
          (z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,z.1.1.2.2.2.2,z.1.2,z.2))
      scalar
    · scalar
  · norm_num
    rw [← add_assoc]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))

abbrev SearchIn (K : Type) (r n : ℕ) := Pair K r n × Wt n × Prices r × Tree r n

/-- Materialize the column array once and pass its handle to the second scan. -/
def cheapestCode : Build K (fun z : SearchIn K r n =>
    cheapest z.1 z.2.1 z.2.2.1 z.2.2.2) (1500*(n+1)*(r+1)) := by
  apply limit
  · apply share (f := fun z : SearchIn K r n => atColumn z.1.1.1 z.2.2.1.1 z.2.2.2.1)
      (g := fun z q => scan (atRow z.1.2.1 z.2.1 z.2.2.1.2 z.2.2.2.2.1 q))
    · apply Build.seq (q := colCode)
        (f := fun z : SearchIn K r n => (z.1.1.1, z.2.2.1.1, z.2.2.2.1))
      scalar
    · apply Build.seq (q := rowCode)
        (f := fun z : SearchIn K r n × (Fin n → Cand (Fin r)) =>
          (z.1.1.2.1,z.1.2.1,z.1.2.2.1.2,z.1.2.2.2.2.1,z.2))
      scalar
  · ring_nf; gcongr <;> decide

end WLMI.Model.Build
end

/-! # Time for one shortest-path search -/
noncomputable section
namespace WLMI.Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {r n a b c : ℕ}

def replace {f : X → Fin n → Y} {i : X → Fin n} {g : X → Y}
    (p : Build K f a) (u : Build K i b) (q : Build K g c) :
    Build K (fun x => Function.update (f x) (i x) (g x)) (a+(b+c+1)+1+(1+n*60)) :=
  (p.pair (u.pair q)).seq changeCell

def locateCode {f : X → Lab r n} {g : X → Fin n} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => locate (f x) (g x)) (a+b+1+(15+r*300)) :=
  (p.pair q).seq locator

def initCode : Build K (fun a : Lab r n => initial a) (20+r*60) := by
  apply limit
  · unfold initial
    apply pair
    · apply table; scalar
    · apply pair <;> apply table <;> exact atom .nil
  · norm_num; omega

def liftCode : Build K (fun z : Prices r × Tree r n × Key =>
    realPrices (liftPrices z.1 z.2.1 z.2.2)) (5+r*400) := by
  apply limit
  · dsimp only [realPrices, liftPrices]
    apply pair <;> apply table <;> scalar
  · norm_num; omega

abbrev PickedEdge (K : Type) (r n : ℕ) := SearchIn K r n × Key × Edge r n
abbrev TickRes (r n : ℕ) := Tree r n ⊕ Option (Plan r n)

def exitCode : Build K (fun z : PickedEdge K r n =>
    (Sum.inr (Option.some (z.2.2.1,
      (setB z.1.2.2.2 z.2.2.1 z.2.1 z.2.2.2.1 z.2.2.2.2).2.2,
      realPrices (liftPrices z.1.2.2.1 z.1.2.2.2 z.2.1))) : TickRes r n)) (200+500*r) := by
  apply limit
  · apply right
    apply some
    apply pair
    · scalar
    apply pair
    · dsimp only [setB]
      apply replace <;> scalar
    · apply Build.seq (q := liftCode)
        (f := fun z : PickedEdge K r n => (z.1.2.2.1,z.1.2.2.2,z.2.1))
      scalar
  · omega

def growCode : Build K (fun z : (PickedEdge K r n × Fin n) × Fin r =>
    (Sum.inl (extend z.1.1.1.2.2.2 z.1.1.2.2.1 z.1.1.2.1 z.1.1.2.2.2.1 z.1.1.2.2.2.2 z.2)
      : TickRes r n)) (250+200*r) := by
  apply limit
  · dsimp only [extend,setB]
    apply left
    apply pair
    · apply replace <;> scalar
    · apply pair <;> apply replace <;> scalar
  · omega

def continueTick (z : PickedEdge K r n) (g : Fin n) : TickRes r n :=
  match locate z.1.1.1.2 g with
  | none => .inr none
  | Option.some u => .inl (extend z.1.2.2.2 z.2.2.1 z.2.1 z.2.2.2.1 z.2.2.2.2 u)

def tickHit (z : PickedEdge K r n) : TickRes r n :=
  match z.1.1.2.2 z.2.2.1 with
  | none => .inr (Option.some (z.2.2.1,
      (setB z.1.2.2.2 z.2.2.1 z.2.1 z.2.2.2.1 z.2.2.2.2).2.2,
      realPrices (liftPrices z.1.2.2.1 z.1.2.2.2 z.2.1)))
  | Option.some g => continueTick z g

def continueCode : Build K (fun z : PickedEdge K r n × Fin n => continueTick z.1 z.2)
    (350+500*r) := by
  apply limit
  · unfold continueTick
    refine' (casesO (K := K) (p := fun z : PickedEdge K r n × Fin n => locate z.1.1.1.1.2 z.2)
      (f := fun _ => (Sum.inr none : TickRes r n))
      (g := fun z u => .inl (extend z.1.1.2.2.2 z.1.2.2.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.2.2 u)) _ _ _).equal _
    rotate_left 3
    · apply locateCode <;> scalar
    · scalar
    · exact growCode
    · intro z; cases locate z.1.1.1.1.2 z.2 <;> rfl
  · omega

def tickHitCode : Build K (@tickHit K r n) (400+500*r) := by
  apply limit
  · unfold tickHit
    refine' (casesO (K := K) (p := fun z : PickedEdge K r n => z.1.1.2.2 z.2.2.1)
      (f := fun z => (Sum.inr (Option.some (z.2.2.1,
      (setB z.1.2.2.2 z.2.2.1 z.2.1 z.2.2.2.1 z.2.2.2.2).2.2,
      realPrices (liftPrices z.1.2.2.1 z.1.2.2.2 z.2.1))) : TickRes r n))
      (g := continueTick) _ _ _).equal _
    rotate_left 3
    · scalar
    · exact exitCode
    · exact continueCode
    · intro z; cases z.1.1.2.2 z.2.2.1 <;> rfl
  · omega

def tickCode : Build K (fun z : SearchIn K r n => tick z.1 z.2.1 z.2.2.1 z.2.2.2)
    (2100*(n+1)*(r+1)) := by
  let p := casesO (p := fun z : SearchIn K r n => cheapest z.1 z.2.1 z.2.2.1 z.2.2.2)
    (f := fun _ => (Sum.inr none : TickRes r n))
    (g := fun z v => tickHit (z,v)) cheapestCode (right (atom .nil)) tickHitCode
  apply limit
  · apply p.equal
    intro z; unfold tick
    cases cheapest z.1 z.2.1 z.2.2.1 z.2.2.2 with
    | none => rfl
    | some v => rcases v with ⟨t,b,a,f⟩; rfl
  · rw [max_eq_right (by omega)]
    ring_nf; gcongr <;> decide

abbrev FindIn (K : Type) (r n : ℕ) := Pair K r n × Wt n × Prices r

def searchCode : Build K (fun z : FindIn K r n => search z.1 z.2.1 z.2.2)
    (2300*(n+1)*(r+1)^2) := by
  apply limit
  · unfold search
    apply join
    apply bounded
    · apply Build.seq (q := initCode) (f := fun z : FindIn K r n => z.1.1.2)
      scalar
    · apply Build.seq (q := tickCode) (f := fun z : FindIn K r n × Tree r n =>
        (z.1.1,z.1.2.1,z.1.2.2,z.2))
      scalar
  · norm_num
    ring_nf; gcongr <;> decide

end WLMI.Model.Build
end

/-! # Compiling the reverse traversal -/
noncomputable section
namespace WLMI.Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {r n a b c : ℕ}

def pivotAt {A : X → Tab K r n} {i : X → Fin r} {e : X → Fin n}
    (p : Build K A a) (u : Build K i b) (q : Build K e c) :
    Build K (fun x => pivot (A x) (i x) (e x)) (a+(b+c+1)+1+(1+r*(4+n*500))) :=
  (p.pair (u.pair q)).seq pivotCode

abbrev MoveIn (K : Type) (r n : ℕ) := Prev r n × Pair K r n × Fin r
abbrev MoveHit (K : Type) (r n : ℕ) := MoveIn K r n × Fin r × Fin n
abbrev MoveRes (K : Type) (r n : ℕ) := (Pair K r n × Fin r) ⊕ Pair K r n

def insertCode : Build K (fun z : MoveHit K r n =>
    (Sum.inr (insertAt z.1.2.1 z.2.1 z.1.2.2 z.2.2) : MoveRes K r n))
    (1200*(n+1)*(r+1)) := by
  apply limit
  · unfold insertAt change
    apply right; apply pair <;> apply pair
    · apply pivotAt <;> scalar
    · apply replace <;> scalar
    · apply pivotAt <;> scalar
    · apply replace <;> scalar
  · ring_nf; omega

def slideCode : Build K (fun z : (MoveHit K r n × Fin n) × Fin r =>
    (Sum.inl (slide z.1.1.1.2.1 z.1.1.2.1 z.1.1.1.2.2 z.1.1.2.2 z.2,z.2) : MoveRes K r n))
    (1200*(n+1)*(r+1)) := by
  apply limit
  · unfold slide change
    apply left; apply pair
    · apply pair <;> apply pair
      · apply pivotAt <;> scalar
      · apply replace <;> scalar
      · apply pivotAt <;> scalar
      · apply replace
        · apply replace <;> scalar
        · scalar
        · scalar
    · scalar
  · ring_nf; omega

def moveKeep (z : MoveHit K r n) (f : Fin n) : MoveRes K r n :=
  match locate z.1.2.1.2.2 f with
  | none => .inr z.1.2.1
  | Option.some v => .inl (slide z.1.2.1 z.2.1 z.1.2.2 z.2.2 v,v)

def moveHit (z : MoveHit K r n) : MoveRes K r n :=
  match z.1.2.1.1.2 z.2.1 with
  | none => .inr (insertAt z.1.2.1 z.2.1 z.1.2.2 z.2.2)
  | Option.some f => moveKeep z f

def keepCode : Build K (fun z : MoveHit K r n × Fin n => moveKeep z.1 z.2)
    (1600*(n+1)*(r+1)) := by
  apply limit
  · unfold moveKeep
    refine' (casesO (K := K)
      (p := fun z : MoveHit K r n × Fin n => locate z.1.1.2.1.2.2 z.2)
      (f := fun z => (Sum.inr z.1.1.2.1 : MoveRes K r n))
      (g := fun z v => .inl (slide z.1.1.2.1 z.1.2.1 z.1.1.2.2 z.1.2.2 v,v))
      _ _ _).equal _
    rotate_left 3
    · apply locateCode <;> scalar
    · scalar
    · exact slideCode
    · intro z; cases locate z.1.1.2.1.2.2 z.2 <;> rfl
  · rw [max_eq_right (by ring_nf; omega)]
    ring_nf; omega

def moveHitCode : Build K (@moveHit K _ r n) (1700*(n+1)*(r+1)) := by
  apply limit
  · unfold moveHit
    refine' (casesO (K := K)
      (p := fun z : MoveHit K r n => z.1.2.1.1.2 z.2.1)
      (f := fun z => (Sum.inr (insertAt z.1.2.1 z.2.1 z.1.2.2 z.2.2) : MoveRes K r n))
      (g := moveKeep) _ _ _).equal _
    rotate_left 3
    · scalar
    · exact insertCode
    · exact keepCode
    · intro z; cases z.1.2.1.1.2 z.2.1 <;> rfl
  · rw [max_eq_right (by gcongr; decide)]
    ring_nf; omega

def moveCode : Build K (fun z : MoveIn K r n => move z.1 z.2) (1800*(n+1)*(r+1)) := by
  apply limit
  · refine' (casesO (K := K)
      (p := fun z : MoveIn K r n => z.1 z.2.2)
      (f := fun z => (Sum.inr z.2.1 : MoveRes K r n))
      (g := fun z v => moveHit (z,v)) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact moveHitCode
    · intro z; dsimp only [move]
      cases z.1 z.2.2 with
      | none => rfl
      | some v => rcases v with ⟨i,e⟩; rfl
  · rw [max_eq_right (by ring_nf; omega)]
    ring_nf; omega

abbrev AugIn (K : Type) (r n : ℕ) := Wt n × State K r n

def walkCode : Build K (fun z : AugIn K r n × Plan r n =>
    (loop (move z.2.2.1) (r+1) (z.1.2.1,z.2.1)).map fun S => (S,z.2.2.2))
    (2000*(n+1)*(r+1)^2) := by
  apply limit
  · apply mapO
    · apply bounded
      · scalar
      · apply Build.seq (q := moveCode)
          (f := fun z : (AugIn K r n × Plan r n) × Pair K r n × Fin r => (z.1.2.2.1,z.2))
        scalar
    · scalar
  · norm_num; ring_nf; omega

def augCode : Build K (fun z : AugIn K r n => augment z.1 z.2)
    (4500*(n+1)*(r+1)^2) := by
  apply limit
  · refine' (casesO (K := K)
      (p := fun z : AugIn K r n => search z.2.1 z.1 z.2.2)
      (f := fun _ => (none : Option (State K r n)))
      (g := fun z v => (loop (move v.2.1) (r+1) (z.2.1,v.1)).map fun S => (S,v.2.2))
      _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := searchCode)
        (f := fun z : AugIn K r n => (z.2.1,z.1,z.2.2))
      scalar
    · scalar
    · exact walkCode
    · intro z; unfold augment
      cases search z.2.1 z.1 z.2.2 with
      | none => rfl
      | some v => rcases v with ⟨j,pr,p⟩; rfl
  · rw [max_eq_right (by ring_nf; omega)]
    ring_nf; omega

end WLMI.Model.Build
end

/-! # Costed deterministic fallback, including all three outputs -/
noncomputable section
namespace WLMI.Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {r n a b c : ℕ}

def totalCode : Build K (fun z : Lab r n × Wt n => total z.1 z.2) (4+r*100) := by
  apply limit
  · unfold total sumRange
    apply fold
    · scalar
    · apply radd
      · apply getD
        · apply mapO <;> scalar
        · scalar
      · scalar
  · norm_num; omega

def countCode : Build K (fun z : Lab r n => total z (fun _ => (1:ℕ))) (4+r*100) := by
  apply limit
  · unfold total sumRange
    apply fold
    · scalar
    · apply nadd
      · apply getD
        · apply mapO <;> scalar
        · scalar
      · scalar
  · norm_num; omega

def peakCode : Build K (fun w : Wt n => peak w) (4+n*50) := by
  apply limit
  · unfold peak
    apply fold
    · scalar
    · simp only [max_def]
      scalar
  · norm_num; omega

def vacantCode : Build K (fun _ : X => vacant r n) (1+r*(2+3)) :=
  table (f := fun _ _ => none) (atom .nil)

def startCode : Build K (fun p : Input K r n => start p.1 p.2.1 p.2.2)
    (50+50*n+30*r) := by
  apply limit
  · apply share (f := fun p : Input K r n => peak p.2.2)
      (g := fun (p : Input K r n) (z : ℝ) => (((p.1,vacant r n),(p.2.1,vacant r n)),
        (fun _ : Fin r => z, fun _ : Fin r => (0:ℝ))))
    · apply Build.seq (q := peakCode) (f := fun p : Input K r n => p.2.2)
      scalar
    · apply pair
      · apply pair <;> apply pair
        · scalar
        · exact vacantCode
        · scalar
        · exact vacantCode
      · apply pair <;> apply table <;> scalar
  · omega

def improveCode : Build K (fun p : Wt n × Lab r n × Lab r n => improve p.1 p.2.1 p.2.2)
    (70+200*r) := by
  apply limit
  · unfold improve
    apply Build.cond
    · apply rle
      · apply Build.seq (q := totalCode) (f := fun z : Wt n × Lab r n × Lab r n => (z.2.1,z.1))
        scalar
      · apply Build.seq (q := totalCode) (f := fun z : Wt n × Lab r n × Lab r n => (z.2.2,z.1))
        scalar
    · scalar
    · scalar
  · norm_num; omega

def finishCode : Build K (fun z : Lab r n × Lab r n => finish z.1 z.2) (40+100*r) := by
  apply limit
  · unfold finish
    apply pair
    · apply Build.cond
      · apply nEq
        · exact (atom .fst).seq countCode
        · exact (atom .fst).seq (atom .len)
      · scalar
      · scalar
    · scalar
  · norm_num; omega

abbrev RoundIn (K : Type) (r n : ℕ) := Wt n × Collect K r n

def roundCode : Build K (fun z : RoundIn K r n => roundStep z.1 z.2)
    (5000*(n+1)*(r+1)^2) := by
  apply limit
  · refine' (casesO (K := K)
      (p := fun z : RoundIn K r n => augment z.1 z.2.1)
      (f := fun z => (Sum.inr (finish z.2.1.1.1.2 z.2.2) : Collect K r n ⊕ Output r n))
      (g := fun z y => .inl (y, improve z.1 z.2.2 y.1.1.2))
      _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := augCode) (f := fun z : RoundIn K r n => (z.1,z.2.1))
      scalar
    · apply right
      apply Build.seq (q := finishCode)
        (f := fun z : RoundIn K r n => (z.2.1.1.1.2,z.2.2))
      scalar
    · apply left
      apply pair
      · scalar
      · apply Build.seq (q := improveCode)
          (f := fun z : RoundIn K r n × State K r n => (z.1.1,z.1.2.2,z.2.1.1.2))
        scalar
    · intro z; unfold roundStep; cases augment z.1 z.2.1 <;> rfl
  · rw [max_eq_right (by omega)]; ring_nf; omega

/-- One family of programs for all dimensions and fields. -/
def fallback : Build K (fun p : Input K r n => solve p) (6000*(n+1)*(r+1)^3) := by
  apply limit
  · unfold solve
    apply getD
    · apply bounded
      · exact pair startCode vacantCode
      · apply Build.seq (q := roundCode)
          (f := fun z : Input K r n × Collect K r n => (z.1.2.2,z.2))
        scalar
    · exact pair (atom .nil) (pair vacantCode vacantCode)
  · rw [max_eq_left (by ring_nf; omega)]
    ring_nf; omega

end WLMI.Model.Build

namespace WLMI
open Model
variable {K : Type} [Field K] [DecidableEq K] {r n : ℕ}

def deterministic (K : Type) [Field K] [DecidableEq K] (r n : ℕ) :
    Cmd K (Input K r n) (Output r n) := Build.fallback.program

theorem deterministic_correct (p : Input K r n) :
    ∃ out t, (deterministic K r n).run p = (out,t) ∧ Correct p out ∧
      t ≤ 6000*(n+1)*(r+1)^3 := by
  have hs := Build.fallback.spec p
  exact ⟨_,_,rfl,hs.1.symm ▸ solve_correct p, hs.2⟩

theorem deterministic_bound (hn : 0 < n) (hr : 0 < r) (p : Input K r n) :
    ∃ out t, (deterministic K r n).run p = (out,t) ∧ Correct p out ∧
      t ≤ 96000*n*r^3 := by
  obtain ⟨out,t,he,hc,ht⟩ := deterministic_correct p
  refine ⟨out,t,he,hc,ht.trans ?_⟩
  calc
    _ ≤ 6000*(2*n)*(2*r)^3 := by gcongr <;> omega
    _ = _ := by ring

end WLMI
end
