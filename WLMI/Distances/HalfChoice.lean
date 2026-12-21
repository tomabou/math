import WLMI.Distances.HalfPath
import WLMI.Distances.Unique

/-! # The event and the distance data structure describe the same frontier -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}

def leftEdit (U : Parts K r n d) (q : Wt n) (e : Fin n) (i : Fin r) (t : Key) :
    Edit K r n d := (some (col U q e i t),some (Fin.castAdd r e))
def rightEdit (U : Parts K r n d) (x : Wt r) (j u : Fin r) (t : Key) :
    Edit K r n d := (some (row U x u t),some (Fin.natAdd n j))

theorem mask_left :
    mask z (update c e (some (t,i))) =
    restrict (mask z c) (some (Fin.castAdd r e)) := by
  funext w
  obtain ⟨w,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective w
  cases w with
  | inl f =>
    by_cases he : f = e <;> simp [mask,restrict,Near.drop,he]
  | inr j =>
    have h : Fin.natAdd n j ≠ Fin.castAdd r e := by intro h; have hh := congrArg Fin.val h; simp at hh; omega
    simp [mask,restrict,Near.drop,h]

theorem mask_right :
    mask (extend z j t i e u) c =
    restrict (mask z c) (some (Fin.natAdd n j)) := by
  funext w
  obtain ⟨w,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective w
  cases w with
  | inl f =>
    have h : Fin.castAdd r f ≠ Fin.natAdd n j := by intro h; have hh := congrArg Fin.val h; simp at hh; omega
    simp [mask,restrict,Near.drop,extend,setB,h]
  | inr v =>
    by_cases hj : v = j <;> simp [mask,restrict,Near.drop,extend,setB,hj]

theorem red_left (he : c e = none) :
    red U x q z (update c e (some (t,i))) = includes (red U x q z c) (some (col U q e i t)) := by
  funext w; apply propext
  constructor
  · rintro (h|⟨f,u,b,hf,rfl⟩)
    · exact .inl (.inl h)
    by_cases hfe : f = e
    · subst f; simp at hf
      rw [hf.1,hf.2]; exact .inr rfl
    · exact .inl (.inr ⟨f,u,b,by simpa [hfe] using hf,rfl⟩)
  · rintro ((h|⟨f,u,b,hf,rfl⟩)|h)
    · exact .inl h
    · have hfe : f ≠ e := by rintro rfl; rw [he] at hf; contradiction
      exact .inr ⟨f,u,b,by simpa [hfe] using hf,rfl⟩
    · cases h
      exact .inr ⟨e,i,t,by simp,rfl⟩

theorem red_right (hu : z.1 u = none) :
    red U x q (extend z j t i e u) c = includes (red U x q z c) (some (row U x u t)) := by
  funext w; apply propext
  constructor
  · rintro (⟨v,b,hv,rfl⟩|h)
    · by_cases hvu : v = u
      · subst v; simp [extend] at hv
        rw [hv]; exact .inr rfl
      · exact .inl (.inl ⟨v,b,by simpa [extend,hvu] using hv,rfl⟩)
    · exact .inl (.inr h)
  · rintro ((⟨v,b,hv,rfl⟩|h)|h)
    · have hvu : v ≠ u := by rintro rfl; rw [hu] at hv; contradiction
      exact .inl ⟨v,b,by simpa [extend,hvu] using hv,rfl⟩
    · exact .inr h
    · cases h
      exact .inl ⟨u,t,by simp [extend],rfl⟩

def leftOver (v : Flags m) := Finset.card (Finset.univ.filter fun i => v i = true)

open Finset in
theorem less {v : Flags m} {j : Fin m} (hj : v j = true) :
    leftOver (restrict v (some j)) + 1 = leftOver v := by
  let s := univ.filter fun i => v i = true
  have he : (univ.filter fun i => restrict v (some j) i = true) = s.erase j := by
    ext i
    rw [mem_filter]
    by_cases h : i = j <;> simp [h,s,Conga.restrict,Near.drop]
  rw [leftOver,he]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩ : j ∈ s)

structure OK (S : Pair K r n) (U : Parts K r n d) (x y : Wt r) (p q : Wt n)
    (z : Tree r n) (c : Cols r n) (B : Bank K r n d k) : Prop where
  path : Paths S x y p q z c
  bank : Ready (blue U p y) (mask z c) (red U x q z c) k (k+1) B
  space : Conga.mass k (k+1) B + leftOver (mask z c) < 2^k

def accepted (U : Parts K r n d) (x q' : Wt r) (p q : Wt n)
    (z : Tree r n) (c : Cols r n) (B : Bank K r n d k)
    (z' : Tree r n) (a : Edit K r n d) (S : Pair K r n) : Prop :=
  ∃ c', mask z' c' = restrict (mask z c) a.2 ∧
    leftOver (mask z' c') < leftOver (mask z c) ∧
    OK S U x q' p q z' c' (event (blue U p q') (mask z c) k B a)

theorem OK.applyEvent {z' : Tree r n} {c' : Cols r n} {a : Edit K r n d}
    (ho : OK S U x y p q z c B) (hp : Paths S x y p q z' c')
    (hm : mask z' c' = restrict (mask z c) a.2)
    (hr : red U x q z' c' = includes (red U x q z c) a.1)
    (hv : ∃ j, a.2 = some j ∧ mask z c j = true) :
    accepted U x y p q z c B z' a S := by
  obtain ⟨j,hj,hj'⟩ := hv
  have he : leftOver (mask z' c')+1 = leftOver (mask z c) := by rw [hm,hj]; exact less hj'
  have hs := ho.space
  obtain ⟨ha,hb⟩ := event_ok a ho.bank (by omega)
  exact ⟨c',hm,by omega,hp,by rw [hm,hr]; exact ha,by omega⟩

variable [DecidableEq K] (A : Tour K (Payload r n) (d+d) (n+r) h)

theorem OK.lower {v : Result K r n d} (ho : OK S U x y p q z c B) (hu : Fits S U)
    (he : best A k (k+1) B = some v) : Lower S x y p q z c v.1 := by
  have hl (w) (hw : red U x q z c w) (j)
      (hj : Conga.live (blue U p y) (mask z c) w j) : v.1 ≤ cost (blue U p y) w j := by
    obtain ⟨v',hv',hv⟩ := (ho.bank.2 w hw j hj).best_le A
    rw [he] at hv'; cases hv'; exact hv
  constructor
  · intro i e s hi he' ha
    rw [← row_cost (U := U) (y := y)]
    exact hl _ (.inl ⟨i,s,hi,rfl⟩) _ (hu.early.mpr ⟨he',ha⟩)
  · intro i e j a he' hj ha
    rw [← col_cost (U := U) (p := p) (i := i)]
    exact hl _ (.inr ⟨e,i,a,he',rfl⟩) _ (hu.late.mpr ⟨hj,ha⟩)

theorem OK.none (ho : OK S U x y p q z c B) (hu : Fits S U)
    (he : best A k (k+1) B = none) :
    cheapest S (gaps (weight p q)) (x,y) z = none := by
  cases hh : cheapest S (gaps (weight p q)) (x,y) z with
  | none => rfl
  | some v =>
    rcases v with ⟨t,j,i,e⟩
    obtain ⟨ha,hj,s,hi,_⟩ := cheapest_mem hh
    have hm (w) (hw : red U x q z c w) (j)
        (hj : Conga.live (blue U p y) (mask z c) w j) : False := by
      obtain ⟨_,hv',_⟩ := (ho.bank.2 w hw j hj).best_le A
      rw [he] at hv'; contradiction
    exfalso
    cases hc : c e with
    | none => exact hm (row U x i s) (.inl ⟨i,s,hi,rfl⟩) (Fin.castAdd r e) (hu.early.mpr ⟨hc,ha.1⟩)
    | some a =>
      rcases a with ⟨b,u⟩
      exact hm (col U q e u b) (.inr ⟨e,u,b,hc,rfl⟩) (Fin.natAdd n j) (hu.late.mpr ⟨hj,ha.2⟩)

end WLMI.Half
end

/-! # One exact ideal step of the inner-product Dijkstra search -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}

abbrev Data (K : Type) (r n d : ℕ) :=
  (Prices r × Wt n × Wt n) × Parts K r n d × Lab r n × Lab r n
abbrev Decision (K : Type) (r n d : ℕ) := (Tree r n × Edit K r n d) ⊕ Prices r
abbrev Stage (K : Type) (r n d : ℕ) := Data K r n d × Tree r n × Result K r n d

def data (S : Pair K r n) (U : Parts K r n d) (x y : Wt r) (p q : Wt n) :
    Data K r n d := (((x,y),p,q),U,S.1.2,S.2.2)

def resume (m : Data K r n d) (z : Tree r n) (t : Key) (j i : Fin r) (e f : Fin n) :
    Decision K r n d :=
  let u := (locate m.2.2.1 f).getD j
  .inl (extend z j t i e u,rightEdit m.2.1 m.1.1.1 j u t)

def target (m : Data K r n d) (z : Tree r n) (t : Key) (j i : Fin r) (e : Fin n) :
    Decision K r n d :=
  match m.2.2.2 j with
  | none => .inr (realPrices (liftPrices m.1.1 z t))
  | some f => resume m z t j i e f

def choose (m : Data K r n d) (z : Tree r n) (v : Result K r n d) :
    Decision K r n d :=
  match finSumFinEquiv.symm v.2.2 with
  | .inl e => .inl (z,leftEdit m.2.1 m.1.2.2 e v.2.1.2.1 v.1)
  | .inr j =>
    match v.2.1.2.2 with
    | none => .inr m.1.1
    | some e => target m z v.1 j v.2.1.2.1 e

def decideStep (m : Data K r n d) (z : Tree r n) (v : Option (Result K r n d)) :
    Decision K r n d :=
  match v with
  | none => .inr m.1.1
  | some u => choose m z u

variable [DecidableEq K] {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)
  (A : Tour K (Payload r n) (d+d) (n+r) h)

def RightStep (S : Pair K r n) (U : Parts K r n d) (x y : Wt r) (p q : Wt n)
    (z : Tree r n) (c : Cols r n) (B : Bank K r n d k) :
    Decision K r n d → Prop
  | .inl (z',a) => accepted U x y p q z c B z' a S
  | .inr xy => adjust H S (weight p q) x y = xy

theorem OK.next (ho : OK S U x y p q z c B) (hu : Fits S U)
    (hv : WLMI.Valid D F S) (g : Legal S x y p q)
    {R : Finset (Fin n)} (hc : Common D F R) (hr : R.card = r) (hf : 0 < defect S) :
    RightStep H S U x y p q z c B
      (decideStep (data S U x y p q) z (best A k (k+1) B)) := by
  cases he : best A k (k+1) B with
  | none =>
    have hh := ho.path.search.cut hv (ho.none A hu he) R hc
    unfold defect at hf
    omega
  | some a =>
    have hlo := ho.lower A hu he
    obtain ⟨hw,hl,ht⟩ := ho.bank.1.best_mem A he
    rcases a with ⟨t,w,j⟩
    dsimp only at hw hl ht hlo
    obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective j
    cases v with
    | inl e =>
      change Conga.live _ _ w (Fin.castAdd r e) at hl
      rcases hw with ⟨i,s,hi,rfl⟩|⟨e',i,b,_,rfl⟩
      · obtain ⟨hc',ha⟩ := hu.early.mp hl
        change t = cost _ _ (Fin.castAdd r e) at ht
        rw [row_cost] at ht
        simp only [decideStep,choose,Equiv.symm_apply_apply,data,row,RightStep]
        exact ho.applyEvent (ho.path.column g hi hc' ha ht hlo) mask_left (red_left hc')
          ⟨Fin.castAdd r e,rfl,hl.1⟩
      · exact absurd hl noCol
    | inr j =>
      change Conga.live _ _ w (Fin.natAdd n j) at hl
      rcases hw with ⟨i,s,_,rfl⟩|⟨e,i,b,hc',rfl⟩
      · exact absurd hl noRow
      obtain ⟨hj,ha⟩ := hu.late.mp hl
      change t = cost _ _ (Fin.natAdd n j) at ht
      rw [col_cost] at ht
      simp only [decideStep,choose,Equiv.symm_apply_apply,data,col,target]
      cases hj' : S.2.2 j with
      | none =>
        have h : SinkPath S (gaps (weight p q)) (x,y) z t :=
          ⟨ho.path.search,i,j,e,ho.path.hit g hc' hj ha ht hlo,hj'⟩
        exact h.adjust H hv g.nonneg
      | some f =>
        obtain ⟨u,hu'⟩ := hv.back hj'
        have hm : Matched S u j f := ⟨hu',hj'⟩
        have hz := (ho.path.search.same _ _ _ hm).trans hj
        simp only [resume,locate_ok hv.ba hu',Option.getD_some,RightStep]
        exact ho.applyEvent (ho.path.target g hv hc' hj ha ht hlo hm)
          mask_right (red_right hz) ⟨Fin.natAdd n j,rfl,hl.1⟩

end WLMI.Half
end

/-! # Cost of padded vectors and labeled endpoints -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₀ B₀ : ℕ}

def concatenate : Build K (fun z : (Fin m → Y) × (Fin n → Y) => Half.join z.1 z.2)
    (1+(m+n)*40) := by
  apply Build.limit
  · apply table
    refine' (casesS (K := K)
      (p := fun z : ((Fin m → Y) × (Fin n → Y)) × Fin (m+n) =>
        (finSumFinEquiv (m := m) (n := n)).symm z.2)
      (f := fun z i => z.1.1 i) (g := fun z i => z.1.2 i) _ _ _).equal _
    rotate_left 3
    · apply Reduce.sepCode; scalar
    · scalar
    · scalar
    · intro z; unfold Half.join
      cases (finSumFinEquiv (m := m) (n := n)).symm z.2 <;> rfl
  · norm_num; omega

def combine {f : X → Fin m → Y} {g : X → Fin n → Y} (a : Build K f A₀) (b : Build K g B₀) :
    Build K (fun x => Half.join (f x) (g x)) (A₀+B₀+1+(1+(m+n)*40)) :=
  (pair a b).seq concatenate

def zeros : Build K (fun _ : X => (0 : Vec K d)) (1+d*5) :=
  table (f := fun _ _ => (0 : K)) (atom .kzero)

def cloudTime (d r n : ℕ) := 10+(n+r)*(200+100*d)
def blueCode : Build K (fun z : Data K r n d => blue z.2.1 z.1.2.1 z.1.1.2)
    (cloudTime d r n) := by
  apply Build.limit
  · unfold blue
    apply combine
    · apply table; apply pair
      · scalar
      · apply combine _ zeros; scalar
    · apply table; apply pair
      · scalar
      · apply combine zeros; scalar
  · unfold cloudTime; ring_nf; omega

def rowCode : Build K (fun z : Parts K r n d × Wt r × Fin r × Key =>
    row z.1 z.2.1 z.2.2.1 z.2.2.2) (120+90*d) := by
  apply Build.limit
  · unfold row
    apply pair
    · apply pair
      · scalar
      · apply combine _ zeros; scalar
    · scalar
  · omega

def colCode : Build K (fun z : Parts K r n d × Wt n × Fin n × Fin r × Key =>
    col z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (130+90*d) := by
  apply Build.limit
  · unfold col
    apply pair
    · apply pair
      · scalar
      · apply combine zeros; scalar
    · scalar
  · omega

def rowBuild {g : X → Parts K r n d} {a : X → Wt r} {i : X → Fin r} {s : X → Key}
    (f : Build K (fun z => (g z,a z,i z,s z)) A₀) :
    Build K (fun z => row (g z) (a z) (i z) (s z)) (A₀+(120+90*d)) := f.seq rowCode

def colBuild {g : X → Parts K r n d} {a : X → Wt n} {e : X → Fin n} {i : X → Fin r}
    {s : X → Key} (f : Build K (fun z => (g z,a z,e z,i z,s z)) A₀) :
    Build K (fun z => col (g z) (a z) (e z) (i z) (s z)) (A₀+(130+90*d)) := f.seq colCode

def give (m : Data K r n d) (i : Fin r) : Edit K r n d :=
  (if m.2.2.1 i = none then Option.some (row m.2.1 m.1.1.1 i 0) else none,none)

def giveCode : Build K (fun z : Data K r n d × Fin r => give z.1 z.2) (250+90*d) := by
  apply Build.limit
  · unfold give
    apply pair
    · apply Build.cond
      · scalar
      · apply Build.some; apply rowBuild; scalar
      · scalar
    · scalar
  · omega

abbrev LastIn (K : Type) (r n d : ℕ) := Data K r n d × Tree r n × Key × Fin r × Fin r × Fin n

def resumeCode : Build K (fun z : LastIn K r n d × Fin n =>
    resume z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.1.2.2.2.2.2 z.2)
    (800+1000*r+90*d) := by
  apply Build.limit
  · dsimp only [resume,extend,setB,rightEdit]
    apply left
    apply pair
    · apply pair
      · apply replace
        · scalar
        · apply getD
          · apply locateCode <;> scalar
          · scalar
        · scalar
      · apply pair <;> apply replace <;> scalar
    · apply pair
      · apply Build.some; apply rowBuild
        apply pair
        · scalar
        · apply pair
          · scalar
          · apply pair
            · apply getD
              · apply locateCode <;> scalar
              · scalar
            · scalar
      · apply Build.some; apply Reduce.backCode; scalar
  · omega

end WLMI.Half
end

/-! # Branching on the minimum pair, including the cost of updating a tree -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₀ B₀ : ℕ}

def targetCode : Build K (fun z : LastIn K r n d =>
    target z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (950+1500*r+90*d) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : LastIn K r n d => z.1.2.2.2 z.2.2.2.1)
      (f := fun z => Sum.inr (realPrices (liftPrices z.1.1.1 z.2.1 z.2.2.1)))
      (g := fun z f => resume z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 f)
      _ _ _).equal _
    rotate_left 3
    · scalar
    · apply right
      apply Build.seq (q := liftCode)
        (f := fun z : LastIn K r n d => (z.1.1.1,z.2.1,z.2.2.1))
      scalar
    · exact resumeCode
    · intro z; unfold target; cases z.1.2.2.2 z.2.2.2.1 <;> rfl
  · omega

def thenTarget (z : Stage K r n d) (j : Fin r) : Decision K r n d :=
  match z.2.2.2.1.2.2 with
  | none => .inr z.1.1.1
  | Option.some e => target z.1 z.2.1 z.2.2.1 j z.2.2.2.1.2.1 e

def thenCode : Build K (fun z : Stage K r n d × Fin r => thenTarget z.1 z.2)
    (1100+1500*r+90*d) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Stage K r n d × Fin r => z.1.2.2.2.1.2.2)
      (f := fun z => Sum.inr z.1.1.1.1)
      (g := fun z e => target z.1.1 z.1.2.1 z.1.2.2.1 z.2 z.1.2.2.2.1.2.1 e)
      _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · apply Build.seq (q := targetCode) (f := fun z : (Stage K r n d × Fin r) × Fin n =>
        (z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,z.1.2,z.1.1.2.2.2.1.2.1,z.2))
      scalar
    · intro z; unfold thenTarget; cases z.1.2.2.2.1.2.2 <;> rfl
  · omega

def chooseCode : Build K (fun z : Stage K r n d => choose z.1 z.2.1 z.2.2)
    (1500+1500*r+200*d) := by
  apply Build.limit
  · refine' (casesS (K := K) (p := fun z : Stage K r n d =>
        (finSumFinEquiv (m := n) (n := r)).symm z.2.2.2.2)
      (f := fun z e => Sum.inl (z.2.1,leftEdit z.1.2.1 z.1.1.2.2 e z.2.2.2.1.2.1 z.2.2.1))
      (g := thenTarget) _ _ _).equal _
    rotate_left 3
    · apply Reduce.sepCode; scalar
    · unfold leftEdit
      apply left; apply pair
      · scalar
      · apply pair
        · apply Build.some; apply colBuild; scalar
        · apply Build.some; apply Reduce.frontCode; scalar
    · exact thenCode
    · intro z; unfold choose
      cases (finSumFinEquiv (m := n) (n := r)).symm z.2.2.2.2 <;> rfl
  · omega

abbrev Call (K : Type) (r n d : ℕ) := Data K r n d × Tree r n × Option (Result K r n d)
def decisionCode : Build K (fun z : Call K r n d => decideStep z.1 z.2.1 z.2.2)
    (1600+1500*r+200*d) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Call K r n d => z.2.2)
      (f := fun z => Sum.inr z.1.1.1)
      (g := fun z v => choose z.1 z.2.1 v) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · apply Build.seq (q := chooseCode) (f := fun z : Call K r n d × Result K r n d =>
        (z.1.1,z.1.2.1,z.2))
      scalar
    · intro z; unfold decideStep; cases z.2.2 <;> rfl
  · omega

end WLMI.Half
end
