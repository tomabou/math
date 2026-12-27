import WLMI.Generator.Basic.StageNode
import WLMI.Generator.Search.StagePress

/-! # Local generators at the leaves and the two visits to each branch -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Walk
variable {n : C → ℕ} (s : Walk C Y n)

structure Tip (n : C → ℕ) where
  j : C
  t : ℕ
  small : Below (n j) 0 t

structure Inner (n : C → ℕ) where
  j : C
  k : ℕ
  t : ℕ
  lt : k < n j
  small : Below (n j) (k+1) t

abbrev dom (C : Zone) (Y : SortTag) := C.input ⊠ₛ .num ⊠ₛ Y

theorem leafCode (hs : Short C n) (z : s.leaf) :
    ∃ (p : Gen (dom C Y ⊠ₛ .num ⊠ₛ Y) Y) (e b : ℕ), ∀ i : C, ∀ x : (.num ⊠ₛ Y).El,
      ∀ t, Below (n i) 0 t →
        let r := p.run ((C.data i,x),t,s.incoming i 0 t)
        r.1 = s.value i 0 (Nat.zero_le _) t ∧ r.2 ≤ 8+C.W i*C.S i^e ∧
          SafeGen (C.S i^b) p ((C.data i,x),t,s.incoming i 0 t) := by
  let j := fun a : Tip n => a.j
  let t := fun a : Tip n => a.t
  let u := fun a : Tip n => (t a,s.incoming (j a) 0 (t a))
  let D := C.more (.num ⊠ₛ Y) j u
  have p : Pull C D j := Pull.more (.num ⊠ₛ Y) j u
  have h : Makes D (.num ⊠ₛ Y) u := Makes.extra (.num ⊠ₛ Y) j u
  have b : Bits D t := ⟨_,hs.pull p,fun a => a.small.bits⟩
  have v : Makes D Y (fun a => s.value (j a) 0 (Nat.zero_le _) (t a)) :=
    z p t ⟨h.fst,b⟩ (fun a => s.point (j a) 0 (t a)) h.snd
  obtain ⟨q,e,l,hq⟩ := Gen.localCode C (X:=.num ⊠ₛ Y) j u v (.num ⊠ₛ Y)
  exact ⟨q,e,l,fun i x t ht => hq ⟨i,t,ht⟩ x⟩

theorem pivotCode (hs : Short C n) (z : s.pivot) :
    ∃ (p : Gen (dom C Y ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y) Y) (e b : ℕ), ∀ i : C, ∀ x : (.num ⊠ₛ Y).El,
      ∀ k (hk : k < n i) t, Below (n i) (k+1) t →
        let r := p.run ((C.data i,x),k,t,s.value i k hk.le (2*t+1))
        r.1 = s.incoming i k (2*t) ∧ r.2 ≤ 8+C.W i*C.S i^e ∧
          SafeGen (C.S i^b) p ((C.data i,x),k,t,s.value i k hk.le (2*t+1)) := by
  let j := fun a : Inner n => a.j
  let k := fun a : Inner n => a.k
  let t := fun a : Inner n => a.t
  let u := fun a : Inner n => (k a,t a,s.value (j a) (k a) a.lt.le (2*t a+1))
  let D := C.more (.num ⊠ₛ .num ⊠ₛ Y) j u
  have p : Pull C D j := Pull.more (.num ⊠ₛ .num ⊠ₛ Y) j u
  have h : Makes D (.num ⊠ₛ .num ⊠ₛ Y) u := Makes.extra (.num ⊠ₛ .num ⊠ₛ Y) j u
  have b : Bits D t := ⟨_,hs.pull p,fun a => a.small.bits⟩
  have d : Short D k := (hs.pull p).down fun a => a.lt.le
  let a := fun x : Inner n => s.point (j x) (k x+1) (t x)
  have v : Makes D Y (fun x => s.incoming (j x) (k x) (2*t x)) := by
    refine (z p k t ⟨h.fst,d.bits⟩ d ⟨h.snd.fst,b⟩ (fun x => x.lt) a
      (h.snd.snd.change ?_)).change ?_
    · intro x; dsimp only [u,value,a]; rw [s.left _ _ x.lt]
    · intro x; dsimp only [incoming,a]; rw [s.right _ _ x.lt]
  obtain ⟨q,e,l,hq⟩ := Gen.localCode C (X:=.num ⊠ₛ .num ⊠ₛ Y) j u v (.num ⊠ₛ Y)
  exact ⟨q,e,l,fun i x k hk t ht => hq ⟨i,k,t,hk,ht⟩ x⟩

theorem mergeCode (hs : Short C n) (z : s.merge) :
    ∃ (p : Gen (dom C Y ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) Y) (e b : ℕ),
      ∀ i : C, ∀ x : (.num ⊠ₛ Y).El, ∀ k (hk : k < n i) t, Below (n i) (k+1) t →
        let r := p.run ((C.data i,x),k,t,s.value i k hk.le (2*t+1),s.value i k hk.le (2*t))
        r.1 = s.value i (k+1) hk t ∧ r.2 ≤ 8+C.W i*C.S i^e ∧
          SafeGen (C.S i^b) p ((C.data i,x),k,t,s.value i k hk.le (2*t+1),s.value i k hk.le (2*t)) := by
  let j := fun a : Inner n => a.j
  let k := fun a : Inner n => a.k
  let t := fun a : Inner n => a.t
  let u := fun a : Inner n => (k a,t a,s.value (j a) (k a) a.lt.le (2*t a+1),
    s.value (j a) (k a) a.lt.le (2*t a))
  let D := C.more (.num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) j u
  have p : Pull C D j := Pull.more (.num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) j u
  have h : Makes D (.num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) u := Makes.extra (.num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) j u
  have b : Bits D t := ⟨_,hs.pull p,fun a => a.small.bits⟩
  have d : Short D k := (hs.pull p).down fun a => a.lt.le
  let a := fun x : Inner n => s.point (j x) (k x+1) (t x)
  have v : Makes D Y (fun x => s.value (j x) (k x+1) x.lt (t x)) := by
    refine z p k t ⟨h.fst,d.bits⟩ d ⟨h.snd.fst,b⟩ (fun x => x.lt) a
      (h.snd.snd.fst.change ?_) (h.snd.snd.snd.change ?_)
    · intro x; dsimp only [u,value,a]; rw [s.left _ _ x.lt]
    · intro x; dsimp only [u,value,a]; rw [s.right _ _ x.lt]
  obtain ⟨q,e,l,hq⟩ := Gen.localCode C (X:=.num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) j u v (.num ⊠ₛ Y)
  exact ⟨q,e,l,fun i x k hk t ht => hq ⟨i,k,t,hk,ht⟩ x⟩

end Walk

end WLMI.Setup
end

/-! # Total assembly cost, including all branches of a static tree -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Walk
variable {n : C → ℕ} (s : Walk C Y n)

def seedData (i : C) : (dom C Y).El := (C.data i,n i,s.seed i (s.initial i))

theorem generator (hs : Short C n) (a : s.leaf) (b : s.pivot) (c : s.merge) :
    ∃ (p : Gen (dom C Y) Y) (v d : C → ℕ), Allows C v ∧ Short C d ∧ ∀ i,
      let r := p.run (s.seedData i)
      r.1 = s.result i ∧ r.2 ≤ 5+v i*2^n i ∧ SafeGen (d i) p (s.seedData i) := by
  obtain ⟨f,e,u,hf⟩ := s.leafCode hs a
  obtain ⟨p,g,v,hp⟩ := s.pivotCode hs b
  obtain ⟨q,r,w,hq⟩ := s.mergeCode hs c
  let tick := fun d => (Allows.const 8).add ((Allows.weight C).mul (Short.scale.pow d))
  let depth : Gen (dom C Y) .num := .seq (.atom .snd) (.atom .fst)
  let z : Gen (dom C Y) Y := .seq (.atom .snd) (.atom .snd)
  refine ⟨.walk depth z f p q,_,_,((tick e).add (Allows.const 2)).add
    (((tick g).add (tick r)).add (Allows.const 15)),
    ((Short.scale.pow u).add (Short.scale.pow v)).add (Short.scale.pow w),?_⟩
  intro i
  let x := (n i,s.seed i (s.initial i))
  let H := C.S i^u+C.S i^v+C.S i^w
  have res := Gen.traverse_ok (n:=n i) (b:=H)
    (lg:=fun t y => WeightBits.SetupBits.history f ((C.data i,x),t,y))
    (lp:=fun k t y => WeightBits.SetupBits.history p ((C.data i,x),k,t,y))
    (lm:=fun k t y y' => WeightBits.SetupBits.history q ((C.data i,x),k,t,y,y'))
    (leaf:=fun t y => f.run ((C.data i,x),t,y))
    (pivot:=fun k t y => p.run ((C.data i,x),k,t,y))
    (merge:=fun k t y y' => q.run ((C.data i,x),k,t,y,y'))
    (u:=fun k _ => s.incoming i k) (v:=s.value i)
    (fun t ht => let h := hf i x t ht
        ⟨h.1,h.2.1,h.2.2.mono (show C.S i^u ≤ H by unfold H; omega)⟩)
    (by intro k hk t _; unfold incoming; rw [s.left i _ hk])
    (fun k hk t ht => let h := hp i x k hk t ht
        ⟨h.1,h.2.1,h.2.2.mono (show C.S i^v ≤ H by unfold H; omega)⟩)
    (fun k hk t ht => let h := hq i x k hk t ht
        ⟨h.1,h.2.1,h.2.2.mono (show C.S i^w ≤ H by unfold H; omega)⟩)
    (n i) le_rfl 0 (by simp [Below])
  rw [s.root_in,s.root_out] at res
  refine ⟨res.1,Nat.add_le_add_left ((Nat.le_add_right ..).trans res.2.1) 5,?_⟩
  rw [SafeGen,WeightBits.SetupBits.history,WeightBits.SetupBits.Allowed.append,WeightBits.SetupBits.Allowed.append]
  have hd : SafeGen H depth (s.seedData i) := by simp [depth,WeightBits.SetupBits.charge]
  have hz : SafeGen H z (s.seedData i) := by simp [z,WeightBits.SetupBits.charge]
  exact ⟨⟨hd,hz⟩,res.2.2⟩

end Walk

theorem Walk.build {n w : C → ℕ} {u : C → X.El} (hu : Makes C X u)
    (hw : ∀ i, 1 ≤ w i) (hn : Ix C n) (hs : Short C n) (ht : Allows C (fun i => w i * 2^n i))
    (s : Walk (C.save X u w hw) Y n) (z : Makes C Y (fun i => s.seed i (s.initial i)))
    (a : s.leaf) (b : s.pivot) (c : s.merge) :
    Makes C Y s.result := by
  have hs' : Short (C.save X u w hw) n := hs
  obtain ⟨p,v,d,hv,hd,hp⟩ := s.generator hs' a b c
  obtain ⟨e,he⟩ := hv.bound
  have hv' : Allows C (fun i => v i * 2^n i) := by
    apply (ht.mul (Short.scale.pow e)).down
    intro i
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (he i)
  have data : Makes C (Walk.dom (C.save X u w hw) Y) s.seedData :=
    (Ix.scale.run.pair hu).pair (hn.run.pair z)
  exact data.thenDo p ((Allows.const 5).add hv')
    ⟨d,hd,fun i => (hp i).2.2⟩ (fun i => ⟨(hp i).1,(hp i).2.1⟩)

end WLMI.Setup
end

/-! # The two visits to an internal node of the search pipeline -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Pipe
open Flow Bands Chase
variable {K X : Type} [Field K] [DecidableEq K] {n d k h l b j χ s u : ℕ}
  (J : Rack K n h) (hn : 0 < n)

variable (W : Tile K l d k (2*b) u χ) (lo M cap : ℕ)
  (a : Reader K (Deck J d k l) X (Tok (Node n)) (Flow.setup 500 s))

def handoff : Reader K (Deck J d k l) a.State (Tok (Node n))
    (cheap 500+(cheap 500+cheap 500+5)+5) :=
  let w := M*2^s
  let ci := startNode (d:=d) (k:=k) (l:=l) J hn
  let o := crossing J d k l M χ lo w
  let c := Batch.reader o.site a.pull (s+1) cap (device J hn W lo M) _ ci
  let f := Emit.reader o c.pull
  let g := Gate.reader (site J d k l lo (2*w)) f.pull _ ci s (2*b)
  c.add (f.add g)

def finish (z : Reader K (Deck J d k l) (handoff J hn W lo M cap a).State
    (Tok (Node n)) (Flow.setup 500 s)) :
    Reader K (Deck J d k l) X (Tok (Node n)) (Flow.setup 500 (s+1)) := by
  let w := M*2^s
  let ci := startNode (d:=d) (k:=k) (l:=l) J hn
  let o := crossing J d k l M χ lo w
  let c := Batch.reader o.site a.pull (s+1) cap (device J hn W lo M) _ ci
  let f := Emit.reader o c.pull
  let g := Gate.reader (site J d k l lo (2*w)) f.pull _ ci s (2*b)
  exact (a.add (c.add (f.add (g.add z)))).cap (by have := setup_join 500 s; omega)

stage_code WLMI.Setup.Pipe.handoff
stage_code WLMI.Setup.Pipe.finish

abbrev packet := SortTag.tree ⊠ₛ .tree

def read {U Y : Type} {t : ℕ} (x : Reader K U X Y t) : packet.El :=
  (tree x.start.program, tree x.pull)

structure Cable (K : Type) [Field K] [DecidableEq K] (n : ℕ) where
  carrier : Type
  cmd : Flow.Pull K carrier (Tok (Node n))

def Cable.input (x : Cable K n) : packet.El := (Tree.atom .copy, tree x.cmd)

end Pipe

end WLMI.Setup
end

/-! # Identifying the two recursively built readers with the original line -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Pipe
open Flow Bands Chase
variable {K X : Type} [Field K] [DecidableEq K] {n d k h l b j χ s u : ℕ}
  (J : Rack K n h) (hn : 0 < n)

variable (W : Supplied K l d k b j χ) (M cap : ℕ)

def offset (M s t : ℕ) := M*2^s*t

theorem offset_top (M s t : ℕ) : offset M s (2*t+1) = offset M (s+1) t+M*2^s := by
  unfold offset; ring

theorem offset_bottom (M s t : ℕ) : offset M s (2*t) = offset M (s+1) t := by
  unfold offset; ring

def untilLevel (s : ℕ) (hs : s ≤ j) : Supplied K l d k b s χ :=
  fun r hr => W r (hr.trans_le hs)

def atAddr (s : ℕ) (hs : s ≤ j) (t : ℕ) :=
  assembleCode J hn (untilLevel W s hs) (offset M s t) M cap

def portion (s : ℕ) (hs : s ≤ j) (t : ℕ) (x : Cable K n) :=
  (atAddr J hn W M cap s hs t).run x.cmd

def nextCable (s : ℕ) (hs : s < j) (t : ℕ) (x : Cable K n) : Cable K n :=
  let a := portion J hn W M cap s hs.le (2*t+1) x
  let g := handoff J hn (W s hs) (offset M (s+1) t) M cap a
  ⟨g.State,g.pull⟩

theorem firstPort (t : ℕ) (x : Cable K n) :
    read (portion J hn W M cap 0 (Nat.zero_le j) t x) =
      read (Leaf.reader (solo J hn d k l M χ (offset M 0 t)) x.cmd) := rfl

theorem lastPort (s : ℕ) (hs : s < j) (t : ℕ) (x : Cable K n) :
    read (portion J hn W M cap (s+1) hs t x) =
    read (finish J hn (W s hs) (offset M (s+1) t) M cap
      (portion J hn W M cap s hs.le (2*t+1) x)
      (portion J hn W M cap s hs.le (2*t) (nextCable J hn W M cap s hs t x))) := by
  unfold nextCable portion atAddr
  rw [offset_top,offset_bottom]
  rfl

theorem atRoot (x : Cable K n) :
    read (portion J hn W M cap j le_rfl 0 x) =
      read ((assembleCode J hn W 0 M cap).run x.cmd) := by
  unfold portion atAddr offset
  rw [mul_zero]
  rfl

end Pipe

end WLMI.Setup
end

/-! # A common generator for the pipelined priority search -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Pipe
open Flow Bands Chase

variable {C : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
  {n d k h l b j χ M cap : C → ℕ}
  {J : ∀ i, Rack (K i) (n i) (h i)} {hn : ∀ i, 0 < n i}
  {W : ∀ i, Supplied (K i) (l i) (d i) (k i) (b i) (j i) (χ i)}
  {x : ∀ i, Cable (K i) (n i)}

def circuit (J : ∀ i, Rack (K i) (n i) (h i)) (hn : ∀ i, 0 < n i)
    (W : ∀ i, Supplied (K i) (l i) (d i) (k i) (b i) (j i) (χ i))
    (M cap : C → ℕ) (x : ∀ i, Cable (K i) (n i)) : Walk C packet j where
  Token i := Cable (K i) (n i)
  initial := x
  step i := nextCable (J i) (hn i) (W i) (M i) (cap i)
  seed _ := Cable.input
  out i s hs t a := read (portion (J i) (hn i) (W i) (M i) (cap i) s hs t a)

def Tiles (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (l d k b j χ : C → ℕ) (W : ∀ i, Supplied (K i) (l i) (d i) (k i) (b i) (j i) (χ i)) :=
  ∀ {D : Zone} {z : D → C}, Pull C D z → ∀ (s : D → ℕ), Ix D s → Short D s →
    ∀ (hs : ∀ i, s i < j (z i)),
    Records.WLMI.Bands.Tile D (fun i => K (z i)) (fun i => kf (z i)) (fun i => kd (z i))
      (fun i => l (z i)) (fun i => d (z i)) (fun i => k (z i))
      (fun i => 2*(b (z i)*2^s i)) (fun i => 2*2^s i) (fun i => χ (z i))
      (fun i => W (z i) (s i) (hs i))

structure Ready (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n d k h l b j χ : C → ℕ) (J : ∀ i, Rack (K i) (n i) (h i))
    (W : ∀ i, Supplied (K i) (l i) (d i) (k i) (b i) (j i) (χ i)) (M cap : C → ℕ) : Prop where
  width : Ix C n
  sparse : Ix C d
  span : Ix C k
  levels : Ix C h
  brief : Short C h
  samples : Ix C l
  batch : Ix C b
  base : Ix C M
  top : Ix C cap
  rack : Records.WLMI.Bands.Rack C K kf kd n h J
  pieces : Tiles C K l d k b j χ W

theorem pack {U X Y : C → Type} {t : C → ℕ} {v : ∀ i, Reader (K i) (U i) (X i) (Y i) (t i)}
    (a : Records.WLMI.Flow.Reader C K U X Y kf kd t v) :
    Makes C packet (fun i => read (v i)) := Makes.pair a.1 a.2.1

theorem unpack {U X Y : C → Type} {t : C → ℕ} {v : ∀ i, Reader (K i) (U i) (X i) (Y i) (t i)}
    (a : Makes C packet (fun i => read (v i))) :
    Records.WLMI.Flow.Reader C K U X Y kf kd t v := ⟨a.fst,a.snd,trivial⟩

theorem Ready.first (g : Ready C K n d k h l b j χ J W M cap) :
    (circuit J hn W M cap x).leaf := by
  intro D z p t et a ha
  have u : Emits D (fun i => tree (a i).cmd) := ha.snd
  refine Makes.change (u:=fun i =>
    read (Leaf.reader (solo (J (z i)) (hn (z i)) (d (z i)) (k (z i)) (l (z i))
      (M (z i)) (χ (z i)) (offset (M (z i)) 0 (t i))) (a i).cmd)) ?_
        (fun i => (firstPort _ _ _ _ _ _ _).symm)
  apply pack
  generate_from [g.width.pull p,g.sparse.pull p,g.span.pull p,g.levels.pull p,g.brief.pull p,
    g.samples.pull p,g.base.pull p,lift_stage g.rack along p,et,u]

end Pipe

end WLMI.Setup
end

/-! # Local generation at internal nodes, with no expansion of child programs -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Pipe
open Flow Bands Chase

variable {C : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
  {n d k h l b j χ M cap : C → ℕ}
  {J : ∀ i, Rack (K i) (n i) (h i)} {hn : ∀ i, 0 < n i}
  {W : ∀ i, Supplied (K i) (l i) (d i) (k i) (b i) (j i) (χ i)}
  {x : ∀ i, Cable (K i) (n i)}

theorem Ready.turn (g : Ready C K n d k h l b j χ J W M cap) :
    (circuit J hn W M cap x).pivot := by
  intro D z p s t es bs et hs a ha
  let v := fun i => portion (J (z i)) (hn (z i)) (W (z i)) (M (z i)) (cap (z i))
    (s i) (hs i).le (2*t i+1) (a i)
  have u := unpack (C:=D) (v:=v) ha
  have r := g.pieces p s es bs hs
  change Makes D packet (fun i => (Tree.atom .copy,tree
    (handoff (J (z i)) (hn (z i)) (W (z i) (s i) (hs i))
      (offset (M (z i)) (s i+1) (t i)) (M (z i)) (cap (z i)) (v i)).pull))
  refine Makes.pair (Emits.leaf .copy) ?_
  generate_from [g.width.pull p,g.sparse.pull p,g.span.pull p,g.levels.pull p,g.brief.pull p,
    g.samples.pull p,g.base.pull p,g.batch.pull p,g.top.pull p,lift_stage g.rack along p,es,bs,et,r,u]

theorem Ready.join (g : Ready C K n d k h l b j χ J W M cap) :
    (circuit J hn W M cap x).merge := by
  intro D z p s t es bs et hs a ha hy
  let v := fun i => portion (J (z i)) (hn (z i)) (W (z i)) (M (z i)) (cap (z i))
    (s i) (hs i).le (2*t i+1) (a i)
  have u := unpack (C:=D) (v:=v) ha
  have r := g.pieces p s es bs hs
  let y := fun i => portion (J (z i)) (hn (z i)) (W (z i)) (M (z i)) (cap (z i))
    (s i) (hs i).le (2*t i)
    (nextCable (J (z i)) (hn (z i)) (W (z i)) (M (z i)) (cap (z i)) (s i) (hs i) (t i) (a i))
  have uy := unpack (C:=D) (v:=y) hy
  refine Makes.change (u:=fun i => read
    (finish (J (z i)) (hn (z i)) (W (z i) (s i) (hs i))
      (offset (M (z i)) (s i+1) (t i)) (M (z i)) (cap (z i)) (v i) (y i))) ?_
    (fun i => (lastPort _ _ _ _ _ _ (hs i) _ _).symm)
  apply pack
  generate_from [g.width.pull p,g.sparse.pull p,g.span.pull p,g.levels.pull p,g.brief.pull p,
    g.samples.pull p,g.base.pull p,g.batch.pull p,g.top.pull p,lift_stage g.rack along p,es,bs,et,r,u,uy]

end Pipe

end WLMI.Setup
end

/-! # Generation of a whole priority line under the leaf-count allowance -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Pipe
open Flow Bands Chase

variable {C : Zone} {K : C → Type} [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
  {n d k h l b j χ M cap : C → ℕ}
  {J : ∀ i, Rack (K i) (n i) (h i)} {hn : ∀ i, 0 < n i}
  {W : ∀ i, Supplied (K i) (l i) (d i) (k i) (b i) (j i) (χ i)}
  {x : ∀ i, Cable (K i) (n i)}

theorem assemble {X : SortTag} {u : C → X.El} {w : C → ℕ}
    (hu : Makes C X u) (hw : ∀ i, 1 ≤ w i) (hj : Ix C j) (hs : Short C j)
    (ht : Allows C (fun i => w i * 2^j i))
    (g : @Ready (C.save X u w hw) K kf kd n d k h l b j χ J W M cap) (hn : ∀ i, 0 < n i) :
    Records.WLMI.Flow.Line C K (fun i => Deck (J i) (d i) (k i) (l i))
      (fun i => Node (n i)) kf kd (fun _ => 500) j
      (fun i => assembleCode (J i) (hn i) (W i) 0 (M i) (cap i)) := by
  refine ⟨?_,trivial⟩
  intro Z f e
  let x := fun i => Cable.mk (Z i) (f i)
  let s : Walk (C.save X u w hw) packet j := @circuit (C.save X u w hw) K kf kd n d k h l b j χ J hn W M cap x
  have seed : Makes C packet (fun i => s.seed i (s.initial i)) :=
    Makes.pair (Emits.leaf .copy) e
  let kf' : ∀ i : C.save X u w hw, Field (K i) := kf
  let kd' : ∀ i : C.save X u w hw, DecidableEq (K i) := kd
  have a := Walk.build hu hw hj hs ht s seed g.first g.turn g.join
  apply unpack
  exact a.change fun i => atRoot (J i) (hn i) (W i) (M i) (cap i) (x i)

end Pipe

end WLMI.Setup
end
