import WLMI.Generator.Linear.StageAssembly
import WLMI.Blocking.MenuPhase
import WLMI.Uniformity.TwinFar

/-! # A balanced selector with handle sharing throughout both branches -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Select
open Weave Menu Model.Build
variable {C D : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    {n d l k h : C → ℕ}

stage_code WLMI.Menu.holesCode
stage_code WLMI.Menu.indexCode

def test {K : Type} [Field K] [DecidableEq K] {n d l : ℕ} (a : ℕ) :
    Cmd K (Epoch.Launch K n d l × Fin (n+1)) Bool :=
  (show Build K (fun z : Epoch.Launch K n d l × Fin (n+1) => decide (a ≤ z.2.val)) 11 from
    natLE (natural a) ((atom .snd).seq (atom .val))).program

stage_code WLMI.Setup.Select.test

def split {K : Type} [Field K] [DecidableEq K] {n d l : ℕ}
    (c : Fin (n+1) → Call K n d l) (s t : ℕ) :=
  dispatchCode (.seq (.atom .fst) (c 0)) c s (2^s*t)

section
variable {K : Type} [Field K] [DecidableEq K] {n d l : ℕ} (c : Fin (n+1) → Call K n d l)

theorem split_succ (s t : ℕ) :
    split c (s+1) t =
      .branch (test (2^(s+1)*t+2^s)) (split c s (2*t+1)) (split c s (2*t)) := by
  unfold split
  rw [show 2^s*(2*t+1)=2^(s+1)*t+2^s by ring,show 2^s*(2*t)=2^(s+1)*t by ring]
  rfl

theorem split_yes {t : ℕ} (h : t < n+1) :
    split c 0 t = .seq (.atom .fst) (c ⟨t,h⟩) := by
  unfold split; rw [pow_zero,one_mul]; exact dite_eq_left h

theorem split_no {t : ℕ} (h : ¬t < n+1) :
    split c 0 t = .seq (.atom .fst) (c 0) := by
  unfold split; rw [pow_zero,one_mul]; exact dite_eq_right h

end

variable (c : ∀ i, Fin (n i+1) → Call (K i) (n i) (d i) (l i))

def cases : Walk C .tree (fun i => Nat.clog 2 (n i+1)) where
  Token _ := PUnit
  initial _ := .unit
  seed _ _ := Tree.atom .copy
  step _ _ _ _ _ := .unit
  out i s _ t _ := tree (split (c i) s t)

def Each : Prop :=
  ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ (x : ∀ i, Fin (n (j i)+1)),
    Ix D (fun i => (x i).val) → Emits D (fun i => tree (c (j i) (x i)))

theorem leaves (hn : Ix C n) (a : Each c) : (cases c).leaf := by
  intro D j p t et v _
  refine Makes.split (et.lt (hn.pull p).succ) ?_ ?_
  · have q := Pull.pick (C:=D) (fun i => t i < n (j i)+1)
    have y := a (p.trans q) (fun i => ⟨t i.val,i.property⟩) (et.pull q)
    exact (Emits.seq (Emits.leaf .fst) y).change fun i =>
      congrArg tree (split_yes (c (j i.val)) i.property).symm
  · have q := Pull.pick (C:=D) (fun i => ¬t i < n (j i)+1)
    have y := a (p.trans q) (fun _ => 0) (Ix.const 0)
    exact (Emits.seq (Emits.leaf .fst) y).change fun i =>
      congrArg tree (split_no (c (j i.val)) i.property).symm

theorem merge (hn : Ix C n) : (cases c).merge := by
  intro D j p s t es bs et hs a hi lo
  refine (Emits.branch (p:=fun i => tree (test (K:=K (j i)) (n:=n (j i)) (d:=d (j i))
    (l:=l (j i)) (2^(s i+1)*t i+2^s i))) ?_ hi lo).change
    (fun i => congrArg tree (split_succ (c (j i)) (s i) (t i)).symm)
  generate_from [hn.pull p,es,bs,et]

end Select

end WLMI.Setup
end

/-! # Charging every deficit case, including the default branch -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Select
open Weave Menu Model.Build
variable {C D : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    {n d l k h : C → ℕ}

theorem build {X : SortTag} {u : C → X.El} {w : C → ℕ}
    (e : ∀ i, Sizes (n i) (d i) (k i) (h i))
    (c : ∀ i, Fin (n i+1) → Call (K i) (n i) (d i) (l i))
    (hu : Makes C X u) (hw : ∀ i, 1 ≤ w i) (hn : Ix C n)
    (en : Ix (C.save X u w hw) n)
    (ht : Allows C (fun i => w i * (n i+1)))
    (a : @Each (C.save X u w hw) K kf kd n d l c) :
    Emits C (fun i => tree (selectCode (e i) (c i))) := by
  have h₁ : Emits C (fun i => tree (indexCode (K:=K i) (n:=n i) (d:=d i) (l:=l i)).program) := by
    generate_from [hn]
  let m := fun i => Nat.clog 2 (n i+1)
  have hm : Ix C m := by unfold m; generate_from [hn]
  have hs : Short C m := by unfold m; generate_from [hn]
  have total : Allows C (fun i => w i * 2^m i) := by
    apply (ht.mul (Short.const 2)).down
    intro i
    rw [mul_assoc,mul_comm (n i+1)]
    exact Nat.mul_le_mul_left _ (MM.padded_side (by decide) (Nat.succ_pos _))
  let s := @cases (C.save X u w hw) K kf kd n d l c
  have y := Walk.build hu hw hm hs total s (Emits.leaf .copy)
    (@leaves (C.save X u w hw) K kf kd n d l c en a) (by intro D j p t k l₁ l₂ l₃ l₄ b v; exact Emits.leaf .copy) (@merge (C.save X u w hw) K kf kd n d l c en)
  refine Emits.seq (Emits.pair (Emits.leaf .copy) h₁)
    (y.change (v:=fun i => tree
      (dispatchCode (.seq (.atom .fst) (c i 0)) (c i) (m i) 0)) ?_)
  intro i
  change tree (split (c i) (m i) 0) = _
  unfold split; rw [mul_zero]

end Select

end WLMI.Setup
end

/-! # The generator required for thin products at variable shapes -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Offer
open Menu Weave
variable {C D : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    {n d l k h χ H b j M f T : C → ℕ}
    {W : ∀ i, Supply (n i) (d i) (k i) (h i) (l i) (χ i)}

structure Shape (H m n w : ℕ) : Prop where
  large : 1 ≤ m
  thick : 1 ≤ n
  thin : 1 ≤ w
  rows : m ≤ 2^H
  cols : n ≤ 2^H
  ratio : w^200 ≤ m^93
  fits : w^2 ≤ n

def take {l H χ m n w : ℕ} (P : Stock l H χ) (s : Shape H m n w) :=
  P.get s.large s.thick s.thin s.rows s.cols s.ratio s.fits

def Available (C : Zone) (l H χ : C → ℕ) (P : ∀ i, Stock (l i) (H i) (χ i)) : Prop :=
  ∀ (D : Zone) (z : D → C) (K : D → Type) [_kf : ∀ i, Field (K i)] [_kd : ∀ i, DecidableEq (K i)]
    (m n w : D → ℕ), Ix D (fun i => l (z i)) → Ix D (fun i => H (z i)) →
    Short D (fun i => H (z i)) → Ix D m → Ix D n → Ix D w →
    ∀ (s : ∀ i, Shape (H (z i)) (m i) (n i) (w i)),
    Emits D (fun i => tree (((take (P (z i)) (s i)).1.get (Twin.world (K i))).code.program)) ∧
    Emits D (fun i => tree (((take (P (z i)) (s i)).2.get (Twin.world (K i))).code.program))

theorem Available.along {P : ∀ i, Stock (l i) (H i) (χ i)}
    (a : Available C l H χ P) (z : D → C) :
    Available D (fun i => l (z i)) (fun i => H (z i)) (fun i => χ (z i)) (fun i => P (z i)) :=
  fun E q K _ _ => a E (fun i => z (q i)) K

structure Ready (C : Zone) (n d k h l χ : C → ℕ)
    (W : ∀ i, Supply (n i) (d i) (k i) (h i) (l i) (χ i)) : Prop where
  size : Ix C n
  dim : Ix C d
  span : Ix C k
  depth : Ix C h
  small : Short C h
  alphabet : Ix C l
  level : Ix C (fun i => (W i).logSize)
  brief : Short C (fun i => (W i).logSize)
  offers : Available C l (fun i => (W i).logSize) χ (fun i => (W i).stock)

theorem Ready.pull (v : Ready C n d k h l χ W) {z : D → C} (p : Pull C D z) :
    Ready D (fun i => n (z i)) (fun i => d (z i)) (fun i => k (z i)) (fun i => h (z i))
      (fun i => l (z i)) (fun i => χ (z i)) (fun i => W (z i)) :=
  ⟨v.size.pull p,v.dim.pull p,v.span.pull p,v.depth.pull p,v.small.pull p,v.alphabet.pull p,
    v.level.pull p,v.brief.pull p,Available.along v.offers z⟩

theorem column {n d k h l χ : ℕ} (W : Supply n d k h l χ)
    (x : ℕ) (hx : n ≤ x) (he : x ≤ n+n) : Shape W.logSize x (d+k) k := by
  have ht : k^200 ≤ n^93 := (Nat.pow_le_pow_left (show k ≤ 2*k by omega) _).trans W.wide
  exact ⟨W.hn.trans_le hx,W.positive,W.pos,by have := W.rows; omega,W.cols,
    ht.trans (Nat.pow_le_pow_left hx _),W.panel (by omega)⟩

theorem tile {n d k h l χ b f M j : ℕ} (W : Supply n d k h l χ)
    (c : Choice n k f M j b) (i : ℕ) (hi : i < j) :
    Shape W.logSize (2*(b*2^i)) (d+k) (2*2^i) := by
  have hx : 2*2^i ≤ 2^j := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hi
  have h : 2*(b*2^i) = b*(2*2^i) := by ring
  have hb := c.nonzero W.hn
  exact ⟨by change 0 < 2*(b*2^i); positivity,W.positive,by change 0 < 2*2^i; positivity,
    by rw [h]; exact (Nat.mul_le_mul_left b hx).trans (c.arm.trans W.rows),W.cols,
    by rw [h]; exact c.thin W.pos W.wide hx,W.panel (hx.trans c.width)⟩

theorem Ready.press (v : Ready C n d k h l χ W) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] :
    Records.WLMI.Panel.Press C K kf kd l n d k (fun i => pressFee (n i) (d i) (k i) (χ i))
      (fun i => (W i).press (Twin.world (K i))) := by
  have g := v.offers C id K n (fun i => d i+k i) k v.alphabet v.level v.brief
    v.size (v.dim.add v.span) v.span (fun i => column (W i) _ le_rfl (by omega))
  have e := v.offers C id K (fun i => n i+n i) (fun i => d i+k i) k v.alphabet v.level v.brief
    (v.size.add v.size) (v.dim.add v.span) v.span (fun i => column (W i) _ (by omega) le_rfl)
  exact ⟨⟨g.1,trivial⟩,⟨e.1,trivial⟩,trivial⟩

theorem Ready.tiles (v : Ready C n d k h l χ W) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] (eb : Ix C b)
    (c : ∀ i, Choice (n i) (k i) (f i) (M i) (j i) (b i)) :
    Pipe.Tiles C K l d k b j χ (fun i => (W i).tiles (c i) (Twin.world (K i))) := by
  intro D z p s es bs hs
  let F := fun i => K (z i)
  have ep := (Ix.const 2).pow es bs
  have g := @v.offers D z F (fun i => kf (z i)) (fun i => kd (z i))
    (fun i => 2*(b (z i)*2^s i)) (fun i => d (z i)+k (z i)) (fun i => 2*2^s i)
    (v.alphabet.pull p) (v.level.pull p) (v.brief.pull p)
    ((Ix.const 2).mul ((eb.pull p).mul ep)) ((v.dim.add v.span).pull p)
    ((Ix.const 2).mul ep) (fun i => tile (W (z i)) (c (z i)) _ (hs i))
  exact ⟨⟨g.1,trivial⟩,⟨g.2,trivial⟩,trivial⟩

end Offer

end WLMI.Setup
end

/-! # Reusing the scalar dimensions throughout the nested decision trees -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Offer
open Menu Weave
variable {C D : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    {n d l k h χ H b j M f T : C → ℕ}
    {W : ∀ i, Supply (n i) (d i) (k i) (h i) (l i) (χ i)}

theorem Ready.cache (v : Ready C n d k h l χ W) (ef : Ix C f)
    (w : C → ℕ) (hw : ∀ i, 1 ≤ w i) :
    ∃ X u, Makes C X u ∧ Ready (C.save X u w hw) n d k h l χ W ∧
      Ix (C.save X u w hw) f := by
  let X := SortTag.num ⊠ₛ .num ⊠ₛ .num ⊠ₛ .num ⊠ₛ .num ⊠ₛ .num ⊠ₛ .num
  let u := fun i => (n i,d i,k i,h i,l i,(W i).logSize,f i)
  have hu : Makes C X u := v.size.run.pair (v.dim.run.pair (v.span.run.pair
    (v.depth.run.pair (v.alphabet.run.pair (v.level.run.pair ef.run)))))
  let D := C.save X u w hw
  have e : Makes D X u := Makes.params D
  refine ⟨X,u,hu,?_,e.snd.snd.snd.snd.snd.snd,ef.bits⟩
  exact ⟨⟨e.fst,v.size.bits⟩,⟨e.snd.fst,v.dim.bits⟩,⟨e.snd.snd.fst,v.span.bits⟩,
    ⟨e.snd.snd.snd.fst,v.depth.bits⟩,v.small,⟨e.snd.snd.snd.snd.fst,v.alphabet.bits⟩,
    ⟨e.snd.snd.snd.snd.snd.fst,v.level.bits⟩,v.brief,v.offers⟩

theorem Ready.rack (v : Ready C n d k h l χ W) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] :
    Records.WLMI.Bands.Rack C K kf kd n h
      (fun i => @Bands.rack (K i) _ _ _ _ (W i).hn (W i).hn (W i).near) := by
  generate_from [v.size,v.depth,v.small]

theorem Ready.parts (v : Ready C n d k h l χ W) (ef : Ix C f) :
    Ix C (fun i => Menu.width (k i) (f i)) ∧ Ix C (fun i => Menu.height (k i) (f i)) ∧
      Short C (fun i => Menu.height (k i) (f i)) ∧ Ix C (fun i => Menu.batch (n i) (k i) (f i)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> generate_from [v.size,v.span,ef]

theorem Ready.pipe (v : Ready C n d k h l χ W) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (ef : Ix C f) (hf : ∀ i, f i ≤ k i^2) :
    Pipe.Ready C K n d k h l (fun i => Menu.batch (n i) (k i) (f i))
      (fun i => Menu.height (k i) (f i)) χ
      (fun i => @Bands.rack (K i) _ _ _ _ (W i).hn (W i).hn (W i).near)
      (fun i => (W i).tiles ((W i).chosen (hf i)) (Twin.world (K i)))
      (fun i => Menu.width (k i) (f i)) (fun i => Flow.limit (Chase.size (n i)) (Menu.height (k i) (f i))) := by
  obtain ⟨eM,ej,_,eb⟩ := v.parts ef
  have e : Ix C (fun i => Chase.size (n i)) :=
    (v.size.add (v.size.add v.size)).change fun i => (Chase.size_eq (n i)).symm
  exact ⟨v.size,v.dim,v.span,v.depth,v.small,v.alphabet,eb,eM,by generate_from [e,ej],
    v.rack K,v.tiles K eb (fun i => (W i).chosen (hf i))⟩

end Offer

end WLMI.Setup
end

/-! # Generating a real blocking phase for any one deficit -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Offer
open Menu Weave
variable {C D : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    {n d l k h χ H b j M f T : C → ℕ}
    {W : ∀ i, Supply (n i) (d i) (k i) (h i) (l i) (χ i)}

theorem Ready.one (v : Ready C n d k h l χ W) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (ek : Allows C k) (ef : Ix C f) (hf : ∀ i, f i ≤ k i^2) (eT : Ix C T) :
    Emits C (fun i => tree (Epoch.phase
      (Menu.assemble (W i) ((W i).chosen (hf i)) ((W i).press (Twin.world (K i)))
        ((W i).tiles ((W i).chosen (hf i)) (Twin.world (K i)))) (T i))) := by
  let a := fun i => Menu.width (k i) (f i)
  let y := fun i => Menu.height (k i) (f i)
  let z := fun i => Menu.batch (n i) (k i) (f i)
  let base := fun i => @Bands.rack (K i) _ _ _ _ (W i).hn (W i).hn (W i).near
  let t := fun i => pressFee (n i) (d i) (k i) (χ i)
  let e := fun i => Menu.assemble (W i) ((W i).chosen (hf i)) ((W i).press (Twin.world (K i)))
        ((W i).tiles ((W i).chosen (hf i)) (Twin.world (K i)))
  obtain ⟨_,ey,sy,_⟩ := v.parts ef
  refine Proofs.WLMI.Epoch.phase C K kf kd n d k h l z y a χ t base e T v.size v.dim
    v.span v.depth v.small v.alphabet ey (v.rack K) ⟨?_,v.press K,trivial⟩ eT
  let w := fun _ : C => 1
  have hw : ∀ i, 1 ≤ w i := fun _ => le_rfl
  obtain ⟨X,u,hu,r,eg⟩ := v.cache ef w hw
  have hq : Allows C (fun i => w i*2^y i) := by
    apply (ek.mul (Short.const 2)).down
    intro i
    unfold w
    rw [one_mul,mul_comm]
    exact ((W i).chosen (hf i)).width
  exact Pipe.assemble (K:=K) hu hw ey sy hq (Ready.pipe (C:=C.save X u w hw) (kf:=kf) (kd:=kd) r K eg hf) (fun i => (W i).hn)

theorem Ready.atCase (v : Ready C n d k h l χ W) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (ek : Allows C k) (x : ∀ i, Fin (n i+1)) (ex : Ix C (fun i => (x i).val)) (eT : Ix C T) :
    Emits C (fun i => tree (Menu.casesAt (K:=K i) (W i) (T i) (x i))) :=
  v.one K ek (ex.min (v.span.power 2)) (fun _ => min_le_right ..) eT

end Offer

end WLMI.Setup
end

/-! # Uniform generation of all dispatch tables for the fast blocking algorithm -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Offer
open Menu Weave
variable {C D : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    {n d l k h χ H b j M f T : C → ℕ}
    {W : ∀ i, Supply (n i) (d i) (k i) (h i) (l i) (χ i)}

theorem Ready.program (v : Ready C n d k h l χ W) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (et : Allows C (fun i => k i*(n i+1))) (eT : Ix C T) :
    Emits C (fun i => tree (Menu.program (K:=K i) (W i) (T i))) := by
  have hk : ∀ i, 1 ≤ k i := fun i => (W i).pos
  obtain ⟨X,u,hu,r,g⟩ := v.cache eT k hk
  refine Select.build (K:=K) (fun i => (W i).toSizes)
    (fun i => Menu.casesAt (K:=K i) (W i) (T i)) hu hk v.size r.size et ?_
  intro D z p x ex
  exact Ready.atCase (C:=D) (kf:=fun i => kf (z i)) (kd:=fun i => kd (z i))
    (r.pull p) (fun i => K (z i)) p.cost x ex (g.pull p)

end Offer

def Records.WLMI.Menu.Supply (C : Zone) (n d k h l χ : C → ℕ)
    (W : ∀ i, Menu.Supply (n i) (d i) (k i) (h i) (l i) (χ i)) : Prop :=
  Offer.Ready C n d k h l χ W ∧ Allows C (fun i => k i*(n i+1))

theorem Proofs.WLMI.Menu.program (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)]
    [kd : ∀ i, DecidableEq (K i)] (n d k h l χ : C → ℕ)
    (W : ∀ i, Menu.Supply (n i) (d i) (k i) (h i) (l i) (χ i)) (T : C → ℕ)
    (gen_9 : Records.WLMI.Menu.Supply C n d k h l χ W) (gen_10 : Ix C T) :
    Emits C (fun i => tree (Menu.program (K:=K i) (W i) (T i))) :=
  gen_9.1.program K gen_9.2 gen_10

end WLMI.Setup
end

/-! # Generating the adaptive digit routine for many pairs -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Rounds.branchCode
stage_code WLMI.Rounds.outputCode
stage_code WLMI.Rounds.after
stage_code WLMI.Rounds.openingCode
stage_code WLMI.Rounds.before
stage_code WLMI.Rounds.process
stage_code WLMI.Rounds.test
stage_code WLMI.Rounds.iterate
stage_code WLMI.Far.plantCode
stage_code WLMI.Far.enter
stage_code WLMI.Far.exitCode
stage_code WLMI.Far.digit
stage_record WLMI.Far.Refiner
stage_code WLMI.Far.keep
stage_code WLMI.Far.refiner
stage_code WLMI.Far.distribute
stage_code WLMI.Far.one
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open LV
open Twin (draw)

theorem Proofs.WLMI.Far.digits (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n r l fee err : C → ℕ) (E : ∀ i, Far.Refiner (K i) (n i) (r i) (l i) (fee i) (err i))
    (a : C → ℕ) (gen_3 : Ix C n)
    (gen_8 : Records.WLMI.Far.Refiner C K kf kd n r l fee err E)
    (gen_9 : Ix C a) (allow_9 : Allows C a) :
    Launch C (fun i => draw (Far.digits (E i) (a i)).tape)
      (fun i => tree (Far.digits (E i) (a i)).body) := by
  refine Launch.process C K _ _
      (fun i => (_root_.WLMI.Far.one (E i)).input (_root_.WLMI.Far.keep _root_.WLMI.Copanel.initialCode))
      (fun i => (_root_.WLMI.Far.one (E i)).input (_root_.WLMI.Far.keep (_root_.WLMI.Copanel.furtherCode (E i).pos)))
      (fun i => _root_.WLMI.Far.digits (E i)) a gen_9 allow_9 ?_ ?_ ?_ ?_
  · generate_from [gen_3,gen_8]
  · generate_from [gen_3,gen_8]
  · intro i; exact _root_.WLMI.Far.digits.eq_1 _
  · intro i k; exact _root_.WLMI.Far.digits.eq_2 _ _

stage_code WLMI.Far.feedCode
stage_code WLMI.Far.payout
stage_code WLMI.Far.publish

end WLMI.Setup
end
