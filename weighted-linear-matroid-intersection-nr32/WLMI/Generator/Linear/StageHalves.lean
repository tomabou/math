import WLMI.Generator.Basic.StageTactic
import WLMI.Generator.Basic.StageBlocks
import WLMI.Generator.Basic.StageFallback
import WLMI.Generator.Basic.StagePull
import WLMI.Generator.Linear.StageSweep

/-! # Iterating partial descriptions defined at every required depth -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

theorem Makes.upTo {n : C → ℕ} {v : ∀ i : C, ∀ k : ℕ, k ≤ n i → Y.El}
    (hn : Ix C n) (hs : Short C n)
    (a : Makes C Y (fun i => v i 0 (Nat.zero_le _)))
    (b : ∀ {D : Zone} {j : D → C}, Pull C D j →
      ∀ (k : D → ℕ), Ix D k → Short D k → (hk : ∀ i, k i < n (j i)) →
        Makes D Y (fun i => v (j i) (k i) (hk i).le) →
        Makes D Y (fun i => v (j i) (k i+1) (hk i))) :
    Makes C Y (fun i => v i (n i) le_rfl) := by
  let w := fun i k => if h : k ≤ n i then v i k h else v i 0 (Nat.zero_le _)
  have hw (i : C) (k : ℕ) (h : k ≤ n i) : w i k = v i k h := dite_eq_left h
  apply Makes.change (u := fun i => w i (n i)) _ (fun i => hw i _ le_rfl)
  apply Makes.iterate (v:=w) hn.run hs (a.change (fun i => (hw i 0 _).symm))
  intro D j p k hk ht he u
  exact (b p k hk ht he (u.change (fun i => hw _ _ (he i).le))).change
    fun i => (hw _ _ (he i)).symm

end WLMI.Setup
end

/-! # Iterating a bilinear formula for a computed number of levels -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.MM.powers (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (static_a static_b static_c static_d : ℕ) (G : C → ℕ)
    (static_F : MM.Formula static_a static_b static_c static_d)
    (g : ∀ i, MM.Growth static_a static_b static_c static_d (G i))
    (h : C → ℕ) (gen_10 : Ix C h) (short_10 : Short C h) :
    Emits C (fun i => tree (MM.powers (K := K i) static_F (g i) (h i)).program) := by
  refine Makes.iterate (Y := .tree)
    (v := fun i k => tree (_root_.WLMI.MM.powers (K := K i) static_F (g i) k).program)
    gen_10.run short_10 ?_ ?_
  · generate_open [WLMI.MM.powers] using []
  · intro D j hp k hk hs he hz
    generate_open [WLMI.MM.powers] using [hk,hs,hz]

stage_code WLMI.MM.indexTest
stage_code WLMI.MM.resizeCode
stage_code WLMI.MM.padProduct
stage_fixed WLMI.MM.padded [a,b,c,d,F]
stage_fixed WLMI.MM.Family.product [a,b,c,s,F]
stage_fixed WLMI.MM.square [F]
stage_code WLMI.MM.blockCode
stage_code WLMI.MM.stitchCode
stage_code WLMI.MM.batch
stage_fixed WLMI.MM.wide [F]
stage_code WLMI.Reduce.combineCode
stage_code WLMI.Reduce.tileCode
stage_fixed WLMI.Reduce.aggregateCode [F]
stage_fixed WLMI.Reduce.dictionary [F]

end WLMI.Setup
end

/-! # Generating a hierarchy whose block size doubles at every descent -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

variable {k b s : C → ℕ}
def width (b k t : ℕ) := b * 2^(k-t)

theorem width_step (b : ℕ) (h : a < n) :
    width b n a = width b n (a+1) + width b n (a+1) := by
  unfold width
  rw [show n-a = n-(a+1)+1 by omega,pow_succ,← mul_assoc,mul_two]

theorem width_bound (h : a ≤ n) : width m n a * 2^a = m * 2^n := by
  unfold width
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem Ix.widthOf (hn : Ix C k) (hs : Short C k) (hb : Ix C b) (ha : Ix C f) :
    Ix C (fun i => width (b i) (k i) (f i)) :=
  hb.mul ((Ix.const 2).pow (hn.sub ha) (hs.down (fun _ => Nat.sub_le ..)))

theorem Makes.doubling {v : C → ℕ → ℕ → X.El}
    (hk : Ix C k) (ht : Short C k) (hb : Ix C b)
    (z : ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ m : D → ℕ, Ix D m →
      Makes D X (fun i => v (j i) 0 (m i)))
    (step : ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ a : D → ℕ, Ix D a → Short D a →
      ∀ m : D → ℕ, Ix D m →
      Makes D X (fun i => v (j i) (a i) (m i + m i)) →
      Makes D X (fun i => v (j i) (a i+1) (m i))) :
    Makes C X (fun i => v i (k i) (b i)) := by
  apply Makes.change (u:=fun i => v i (k i) (width (b i) (k i) (k i))) _ (fun i => by simp [width])
  refine Makes.iterate (v:=fun i a => v i a (width (b i) (k i) a)) hk.run ht ?_ ?_
  · exact z (Pull.refl _) _ (hk.widthOf ht hb (Ix.const 0))
  intro D j p a ha hs he u
  exact step p _ ha hs _ ((hk.pull p).widthOf (ht.pull p) (hb.pull p) ha.succ)
    (u.change (fun i => by rw [width_step _ (he i)]))

end WLMI.Setup
end

/-!
# Only two lengths occur at a given depth of a balanced binary split

Empty and oversized candidate lengths are clipped to the interval
[1,2^k]. Both instruction subtrees live in the state of one counted
iteration. Repeated uses copy a handle.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

def clip (k m : ℕ) := min (2^k) (max m 1)

theorem clip_pos : 0 < clip k m := by unfold clip; positivity
theorem clip_le : clip k m ≤ 2^k := min_le_left ..
theorem clip_eq (h : 0 < m) (e : m ≤ 2^k) : clip k m = m := by
  unfold clip; rw [max_eq_left h,min_eq_right e]

theorem near_clip (e : m ≤ 2^k) (d : m ≤ a) (h : a ≤ m+1) :
    m ≤ clip k a ∧ clip k a ≤ m+1 := by
  unfold clip
  omega

theorem half_small (e : m ≤ 2^(k+1)) : m/2 ≤ 2^k := by
  rw [pow_succ] at e
  omega

theorem rest_small (e : m ≤ 2^(k+1)) : m-m/2 ≤ 2^k := by
  rw [pow_succ] at e
  omega

theorem scale_width (m : ℕ) (h : k < n) :
    m / 2^(n-k) = m / 2^(n-(k+1)) / 2 := by
  rw [Nat.div_div_eq_div_mul,← pow_succ,show n-(k+1)+1 = n-k by omega]

theorem width_le (h : m ≤ 2^n) (e : k ≤ n) :
    m / 2^(n-k) ≤ 2^k := by
  have he : m ≤ 2^k * 2^(n-k) := by rw [← pow_add,Nat.add_sub_of_le e]; exact h
  exact (Nat.div_le_div_right he).trans (by rw [Nat.mul_div_cancel _ (by positivity)])

theorem Ix.clip (a : Ix C f) (b : Short C f) (c : Ix C g) :
    Ix C (fun i => Setup.clip (f i) (g i)) :=
  ((Ix.const 2).pow a b).min (c.max (Ix.const 1))

theorem Ix.width (a : Ix C f) (b : Ix C g) (e : Short C g) (d : Ix C h) :
    Ix C (fun i => f i / 2^(g i-h i)) :=
  a.div ((Ix.const 2).pow (b.sub d) (e.down (fun _ => Nat.sub_le ..)))

end WLMI.Setup
end

/-! # The source of randomness and the program are generated by the same iteration -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Launch
variable {t : C → Twin.Draw} {p : C → Twin.Tree}

theorem bundle (h : Launch C t p) :
    Makes C (.draw ⊠ₛ .tree) (fun i => (t i,p i)) := Makes.pair h.1 h.2

theorem separate (h : Makes C (.draw ⊠ₛ .tree) (fun i => (t i,p i))) :
    Launch C t p := ⟨h.fst,h.snd⟩

theorem iterate {n : C → ℕ} {z : C → ℕ → Twin.Draw} {v : C → ℕ → Twin.Tree}
    (hn : Ix C n) (hs : Short C n)
    (a : Launch C (fun i => z i 0) (fun i => v i 0))
    (b : ∀ {D : Zone} {j : D → C}, Pull C D j →
      ∀ (k : D → ℕ), Ix D k → Short D k → (∀ i, k i < n (j i)) →
        Launch D (fun i => z (j i) (k i)) (fun i => v (j i) (k i)) →
        Launch D (fun i => z (j i) (k i+1)) (fun i => v (j i) (k i+1))) :
    Launch C (fun i => z i (n i)) (fun i => v i (n i)) := by
  apply separate
  apply Makes.iterate (Y := .draw ⊠ₛ .tree) (v := fun i k => (z i k,v i k)) hn.run hs a.bundle
  intro D j h k e l u p
  exact (b h k e l u (separate p)).bundle

end Launch

end WLMI.Setup
end

/-! # The multiplication subroutine remains available at every recursion depth -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

def Records.WLMI.Gauss.Scheme (C : Zone) (K : C → Type) [_kf : ∀ i, Field (K i)] [_kd : ∀ i, DecidableEq (K i)]
    (r L : C → ℕ) (P : ∀ i, Gauss.Scheme (K i) (r i) (L i)) : Prop :=
  ∀ (D : Zone) (j : D → C), Pull C D j →
    ∀ n : D → ℕ, ∀ hn : ∀ i, 0 < n i, ∀ he : ∀ i, n i ≤ r (j i), Ix D n →
      Emits D (fun i => tree ((P (j i)).products _ (hn i) (he i)).program)

theorem Scheme_pull {C D : Zone} {j : D → C} {K : C → Type}
    [_kf : ∀ i, Field (K i)] [_kd : ∀ i, DecidableEq (K i)]
    {r L : C → ℕ} {P : ∀ i, Gauss.Scheme (K i) (r i) (L i)}
    (hp : Pull C D j) (h : Records.WLMI.Gauss.Scheme C K r L P) :
    Records.WLMI.Gauss.Scheme D (fun i => K (j i)) (fun i => r (j i)) (fun i => L (j i))
      (fun i => P (j i)) :=
  fun _ _ u => h _ _ (hp.trans u)

theorem Proofs.WLMI.Gauss.Scheme.products (C : Zone) (K : C → Type) [_kf : ∀ i, Field (K i)] [_kd : ∀ i, DecidableEq (K i)]
    (r L : C → ℕ) (P : ∀ i, Gauss.Scheme (K i) (r i) (L i))
    (n : C → ℕ) (hn : ∀ i, 0 < n i) (he : ∀ i, n i ≤ r i)
    (gen_5 : Records.WLMI.Gauss.Scheme C K r L P) (gen_6 : Ix C n) :
    Emits C (fun i => tree ((P i).products _ (hn i) (he i)).program) :=
  gen_5 C id (Pull.refl C) _ hn he gen_6

theorem Proofs.WLMI.Gauss.scheme (C : Zone) (K : C → Type) [_kf : ∀ i, Field (K i)] [_kd : ∀ i, DecidableEq (K i)]
    (static_a static_d : ℕ) (static_F : MM.Family static_a static_a static_a (static_a+static_a+static_d))
    (ha : ∀ _ : C, 0 < static_a) (r : C → ℕ) :
    Records.WLMI.Gauss.Scheme C K r (fun i => Gauss.stretch static_F (r i))
      (fun i => Gauss.scheme static_F (ha i) (r i)) := by
  intro D j hp n hn he e
  let b := static_F.base ^ static_a
  have m (i : D) : n i ≤ b ^ Nat.clog b (n i) :=
    Nat.le_pow_clog (Nat.one_lt_pow (ha (j i)).ne' (show 1 < static_F.base from static_F.large)) _
  exact Proofs.WLMI.MM.Family.product D (fun i => K (j i)) (fun i => _kf (j i))
    (fun i => _kd (j i)) _ _ _ n n n _ static_F (fun _ => ⟨by omega,by omega,by omega⟩)
    (fun i => Nat.clog b (n i)) m m m e e e ((Ix.const b).clog e) (e.bits.clog _)

end WLMI.Setup
end

/-! # Building a parent from two preceding lengths -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Split
variable {m n k z : C → ℕ}
  (v : ∀ (_ : C) (k m : ℕ), 0 < m → m ≤ 2^k → X.El)

def cell (i : C) (k a : ℕ) := v i k (clip k a) clip_pos clip_le
def span (i : C) (k a : ℕ) : (X ⊠ₛ X).El := (cell v i k a,cell v i k (a+1))

theorem congr {i : C} {b a d : ℕ} (hp : 0 < a) (he : a ≤ 2^b)
    (g : 0 < d) (p : d ≤ 2^b) (e : a = d) : v i b a hp he = v i b d g p := by
  subst a; rfl

theorem cell_eq {i : C} {b a : ℕ} (hp : 0 < a) (he : a ≤ 2^b) :
    cell v i b a = v i b a hp he := congr v _ _ _ _ (clip_eq hp he)

theorem nearby (u : Makes C (X ⊠ₛ X) (fun i => span v i (k i) (z i)))
    (hz : Ix C z) (hm : Ix C m) (hp : ∀ i, 0 < m i) (he : ∀ i, m i ≤ 2^(k i))
    (h : ∀ i, z i ≤ m i ∧ m i ≤ z i+1) :
    Makes C X (fun i => v i (k i) (m i) (hp i) (he i)) := by
  apply (Makes.cond (hm.eq hz) u.fst u.snd).change
  intro i
  simp only [span]
  have := h i
  split
  · rename_i e
    rw [← e]
    exact cell_eq v _ _
  · have e : z i + 1 = m i := by omega
    rw [e]
    exact cell_eq v _ _

def Single : Prop :=
  ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ a : D → ℕ, Ix D a → Short D a →
    Makes D X (fun i => v (j i) (a i+1) 1 (by decide) (by exact Nat.one_le_two_pow))

def Double : Prop :=
  ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ a : D → ℕ, Ix D a → Short D a →
    ∀ m : D → ℕ, Ix D m → ∀ hp : ∀ i, 1 < m i, ∀ e : ∀ i, m i ≤ 2^(a i+1),
      Makes D X (fun i => v (j i) (a i) (m i/2) (by have := hp i; omega) (half_small (e i))) →
      Makes D X (fun i => v (j i) (a i) (m i-m i/2) (by have := hp i; omega) (rest_small (e i))) →
      Makes D X (fun i => v (j i) (a i+1) (m i) (Nat.zero_lt_of_lt (hp i)) (e i))

theorem nextItem (hs : Single v) (hd : Double v) {j : D → C} (p : Pull C D j)
    {k z m : D → ℕ} (hk : Ix D k) (ht : Short D k) (hz : Ix D z)
    (u : Makes D (X ⊠ₛ X) (fun i => span v (j i) (k i) (z i)))
    (hm : Ix D m) (hp : ∀ i, 0 < m i) (he : ∀ i, m i ≤ 2^(k i+1))
    (hn : ∀ i, z i ≤ m i/2 ∧ m i-m i/2 ≤ z i+1) :
    Makes D X (fun i => v (j i) (k i+1) (m i) (hp i) (he i)) := by
  apply Makes.split (hm.eq (Ix.const 1))
  · let h := fun i => m i = 1
    have w := Pull.pick (C:=D) h
    apply (hs (p.trans w) _ (hk.pull w) (ht.pull w)).change
    intro i
    exact congr v _ _ _ _ i.property.symm
  · let h := fun i => ¬ m i = 1
    have w := Pull.pick (C:=D) h
    have e (i : D.pick h) : 1 < m i.val := by
      have := hp i.val
      have hi := i.property
      unfold h at hi
      omega
    have x := hm.pull w
    have l := x.div (Ix.const 2)
    apply hd (p.trans w) _ (hk.pull w) (ht.pull w) _ x e (fun i => he i.val)
    · exact nearby (C:=D.pick h) (fun i => v (j i.val)) (u.pull w) (hz.pull w) l
        (fun i => by have := e i; omega) (fun i => half_small (he i.val))
        fun i => by have := hn i.val; omega
    · exact nearby (C:=D.pick h) (fun i => v (j i.val)) (u.pull w) (hz.pull w) (x.sub l)
        (fun i => by have := e i; omega) (fun i => rest_small (he i.val))
        fun i => by have := hn i.val; omega

end Split

end WLMI.Setup
end

/-!
# A possibly long repetition with the loop-invariant operands saved once

The number of iterations can attain the weight of the context. The
body receives handles for the captured data and the previous result.
The loop has no implicit assumption of constant-cost initialization.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

theorem Makes.thenDo {u : C → X.El} {v : C → Y.El} {g : C → ℕ}
    (a : Makes C X u) (p : Gen X Y) (t : Allows C g) (safe : Under C p u)
    (h : ∀ i, (p.run (u i)).1 = v i ∧ (p.run (u i)).2 ≤ g i) : Makes C Y v := by
  obtain ⟨q,hq,eq,sq⟩ := a
  apply Makes.intro (q.seq p) (eq.add t) (sq.seq safe hq)
  intro i
  simp only [Gen.run,Model.addCost,hq]
  exact ⟨(h i).1,Nat.add_le_add_left (h i).2 _⟩

theorem Makes.repeatWith {n : C → ℕ} {v : C → ℕ → Y.El} {u : C → X.El}
    (hn : Makes C .num n) (hs : Allows C n) (a : Makes C Y (fun i => v i 0))
    (p : Makes C X u)
    (b : ∀ {D : Zone} (j : D → C) (k : D → ℕ), Makes D X (fun i => u (j i)) →
        Makes D Y (fun i => v (j i) (k i)) → Makes D Y (fun i => v (j i) (k i+1))) :
    Makes C Y (fun i => v i (n i)) := by
  let I := (i : C) × Fin (n i)
  let j := fun i : I => i.1
  let idx := fun i : I => i.2.val
  let A := X ⊠ₛ .num ⊠ₛ Y
  let data := fun i => (C.S i,u i,n i,v i 0)
  have dat : Makes C (.num ⊠ₛ A) data := Ix.scale.run.pair (p.pair (hn.pair a))
  let st := fun i : I => (data (j i),idx i,v (j i) (idx i))
  let D : Zone := ⟨I,(.num ⊠ₛ A) ⊠ₛ .num ⊠ₛ Y,st,fun i => C.S (j i),
    fun _ => 1,fun i => C.large _,fun _ => le_rfl⟩
  have state := Makes.params D
  obtain ⟨q,hq,eq,sq⟩ := b (D:=D) j idx state.fst.snd.fst state.snd.snd
  obtain ⟨e,he⟩ := eq.bound
  let body := (Gen.frame A (.num ⊠ₛ Y)).seq q
  let t : Gen (.num ⊠ₛ A) .num := .seq (.atom .snd) (.seq (.atom .snd) (.atom .fst))
  let z : Gen (.num ⊠ₛ A) Y := .seq (.atom .snd) (.seq (.atom .snd) (.atom .snd))
  apply dat.thenDo (.fold t z body) ((Allows.const 8).add
    (hs.mul (((Short.const 4).add (Short.scale.pow e)).add (Short.const 4))))
  · obtain ⟨l,hl⟩ := sq.bound
    refine ⟨_,Short.scale.pow l,fun i => ?_⟩
    apply SafeGen.fold (u:=v i) (n:=n i)
    · simp [t,WeightBits.SetupBits.charge]
    · simp [z,WeightBits.SetupBits.charge]
    · rfl
    · rfl
    · intro k hk
      let x : I := ⟨i,k,hk⟩
      exact ⟨hq x,SafeGen.seq.mpr ⟨Gen.frame_safe _ _ _,hl x⟩⟩
  intro i
  have r := Gen.iterations_ok (v:=(v i 0,3)) (f:=v i)
    (g:=fun k y => body.run (data i,k,y)) (n:=n i) (a:=4+C.S i^e) rfl
    (by
      intro k hk
      let x : I := ⟨i,k,hk⟩
      have hh : (q.run (D.data x)).2 ≤ 1*C.S i^e := he x
      rw [one_mul] at hh
      simp only [body,Gen.run,Model.addCost]
      exact ⟨hq x,Nat.add_le_add_left hh _⟩)
  change _ = v i (n i) ∧ 4+_ ≤ _
  simp only [t,z,data,Gen.run,Gen.ticks,Prim.eval,Model.addCost]
  exact ⟨r.1,by rw [mul_comm (n i)]; exact (Nat.add_le_add_left r.2 4).trans (by dsimp; omega)⟩

end WLMI.Setup
end

/-! # Generating the recursive generalized inverse and rank tests -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Gauss.power (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (r L : C → ℕ) (P : ∀ i, Gauss.Scheme (K i) (r i) (L i))
    (k : C → ℕ) (h : ∀ i, 2 ^ k i ≤ r i)
    (gen_5 : Records.WLMI.Gauss.Scheme C K r L P) (gen_6 : Ix C k) (short_6 : Short C k) :
    Records.WLMI.Gauss.Engine C K kf kd (fun i => 2^k i)
      (fun i => Gauss.level (L i)*(k i+1)*2^k i*2^k i)
      (fun i => Gauss.power (P i) (k i) (h i)) := by
  have he (i : C) (b : ℕ) (u : b ≤ k i) : 2^b ≤ r i :=
    (Nat.pow_le_pow_right (by decide) u).trans (h i)
  refine ⟨Makes.upTo (Y:=.tree) (v:=fun i b u =>
    tree ((_root_.WLMI.Gauss.power (P i) b (he i b u)).code.program))
    gen_6 short_6 ?_ ?_, trivial⟩
  · generate_open [WLMI.Gauss.power] using []
  · intro D j hp b hb hs e hz
    have q : Records.WLMI.Gauss.Engine D (fun i => K (j i)) (fun i => kf (j i))
        (fun i => kd (j i)) (fun i => 2^b i) (fun i => Gauss.level (L (j i))*(b i+1)*2^b i*2^b i)
        (fun i => _root_.WLMI.Gauss.power (P (j i)) (b i) (he _ _ (e i).le)) := ⟨hz,trivial⟩
    generate_open [WLMI.Gauss.power] using [Scheme_pull hp gen_5,hb,hs,q]

stage_record WLMI.Gauss.Rect
stage_code WLMI.Gauss.Rect.loosen
stage_code WLMI.Gauss.Engine.trim
stage_code WLMI.Gauss.eliminate
stage_fixed WLMI.Gauss.fast [a,d,F]
stage_code WLMI.Gauss.chosenCode
stage_code WLMI.Gauss.inverseCode
stage_code WLMI.Gauss.profileCode

end WLMI.Setup
end

/-! # Compiling all balanced sizes in one polylogarithmic pass -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

open Split

theorem Makes.halves {m n : C → ℕ}
    {v : ∀ (_ : C) (k m : ℕ), 0 < m → m ≤ 2^k → X.El}
    (hm : Ix C m) (hn : Ix C n) (ht : Short C n)
    (hp : ∀ i, 0 < m i) (he : ∀ i, m i ≤ 2^(n i))
    (a : Makes C X (fun i => v i 0 1 (by decide) (by decide)))
    (hs : Single v) (hd : Double v) :
    Makes C X (fun i => v i (n i) (m i) (hp i) (he i)) := by
  let w := fun i k => m i / 2^(n i-k)
  let f := fun i k => span v i k (w i k)
  suffices u : Makes C (X ⊠ₛ X) (fun i => f i (n i)) by
    apply u.fst.change
    intro i
    change cell v i (n i) (w i (n i)) = _
    simp only [w,tsub_self,pow_zero,Nat.div_one]
    exact cell_eq v _ _
  refine Makes.upTo (Y:=X ⊠ₛ X) (v:=fun i k _ => f i k) hn ht ?_ ?_
  · apply (a.pair a).change
    intro i
    exact Prod.ext (Split.congr v _ _ _ _ (by simp [clip]))
      (Split.congr v _ _ _ _ (by simp [clip]))
  intro D j p k hk hb hx prev
  let m' := fun i => m (j i)
  let n' := fun i => n (j i)
  let a := fun i => w (j i) (k i)
  let b := fun i => w (j i) (k i+1)
  have sm : Ix D m' := hm.pull p
  have sn : Ix D n' := hn.pull p
  have h₁ : Ix D a := sm.width sn (ht.pull p) hk
  have h₂ : Ix D b := sm.width sn (ht.pull p) hk.succ
  have H (d : D → ℕ) (h : Ix D d) (hd' : ∀ i, b i ≤ d i ∧ d i ≤ b i+1) :
      Makes D X (fun i => cell v (j i) (k i+1) (d i)) := by
    apply nextItem v hs hd p hk hb h₁ prev
      (hk.succ.clip (hb.add (Short.const 1)) h) (fun _ => clip_pos) (fun _ => clip_le)
    intro i
    have l : b i ≤ 2^(k i).succ := width_le (he (j i)) (hx i)
    have q := near_clip l (hd' i).1 (hd' i).2
    have e : a i = b i / 2 := scale_width _ (hx i)
    omega
  exact (H b h₂ (fun _ => ⟨le_rfl,Nat.le_succ _⟩)).pair
    (H _ h₂.succ fun _ => ⟨Nat.le_succ _,le_rfl⟩)

end WLMI.Setup
end
