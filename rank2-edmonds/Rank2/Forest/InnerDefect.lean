import Rank2.Forest.InnerPredict
import Rank2.Forest.Anchor
import Rank2.Forest.Sample

/-! Locating the scalar obstruction at a successful compressed
displacement. All tests use data already in the displaced table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Duo Run Code Forecast

structure Defect (k : ℕ) where
  pin : Fin k → Fin 2
  i : Fin k
  j : Fin k
  tag : Tag

variable {k d h w : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {C : Mid k K} {b : Right k K} {T : FullTree k} {s : Defect k}

structure Valid (T : FullTree k) (C : Mid k K) (b : Right k K) (s : Defect k) : Prop where
  chosen : ∀ i, b (i,s.pin i) () ≠ 0
  value : Tag.coeff (T.predicted C b) C b s.i s.j s.tag ≠ 0

def tagAt : Fin 5 → Tag := ![.direct,.diagonal,.mixed,.cubic,.quartic]

theorem at_tag (u : Tag) : ∃ t, tagAt t = u := by
  cases u
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

def targetAt (k : ℕ) (i : Fin (k*(k*5))) : Target k Unit :=
  let a : Fin k × Fin (k*5) := finProdFinEquiv.symm i
  let b : Fin k × Fin 5 := finProdFinEquiv.symm a.2
  ⟨a.1,b.1,(),tagAt b.2⟩

def targets (k : ℕ) : List (Target k Unit) := List.ofFn (targetAt k)

theorem length (k : ℕ) : (targets k).length = k*(k*5) := by simp [targets]

abbrev Room (k : ℕ) := Both (Data k) (Row k)

def sample (k : ℕ) : Sample (Room k) k Unit :=
  ⟨Code.get .snd,Bank.pull .fst (core k),Bank.pull .fst (Inner.col k)⟩

def locate (T : FullTree k) : Select (Data k) (Defect k) :=
  let z := sample k
  .keep (predicted T)
    ((anchors (Support.all k) () z.read).bind fun a =>
      (Flow.choose z.flag (targets k)).bind fun e =>
        .send ⟨a,e.i,e.j,e.tag⟩ .fst)

def findW (k : ℕ) := predictW k + (k*6 + k*(k*5)*(Sample.work 4+1))
def findH (k h : ℕ) := Sample.peak (high k h)

theorem located (hC : Small g h C) (hb : Small g h b)
    (hs : Bridge.Safe T C b) (hn : Bridge.Bad T C b) :
    Selects g (locate T) (C,b) (Valid T C b) (findW k) (findH k h) := by
  classical
  have hp := predict_ok hC hb T
  let a := T.predicted C b
  have hh : h ≤ high k h := by unfold high; omega
  have hr : (sample k).Ready g ((C,b),a) a C b 4 (high k h) :=
    ⟨Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hp.low,
      ((core_ok hC b).before (B := Row k) a).weaken le_rfl hh,
      ((col_ok C hb).before (B := Row k) a).weaken le_rfl hh⟩
  have hf := anchors_ok (Support.all k) () hr.supplies
  have hc : count (Support.all k) = k := by simp [count,Support.all]
  rw [hc] at hf
  have hv : ∃ t ∈ targets k, t.fails a C b := by
    obtain ⟨i,j,_,_,u,he⟩ := Tag.fail hn
    obtain ⟨t,rfl⟩ := at_tag u
    refine ⟨⟨i,j,(),tagAt t⟩,List.mem_ofFn.mpr ⟨finProdFinEquiv
      (i,finProdFinEquiv (j,t)),by simp [targetAt]⟩,?_⟩
    have hb' : actual b () = b := by ext i ⟨⟩; rfl
    simpa [Target.fails,hb',a] using he
  have he := Arrives.pick (p := (sample k).flag) (l := targets k)
    (fun t => Tag.coeff a C (actual b t.c) t.i t.j t.tag ≠ 0)
    (fun t _ => Sample.flag_ok hr t) hv
  rw [length] at he
  have hm : high k h ≤ findH k h := by unfold findH Sample.peak; omega
  refine (Arrives.keep (v := k*6 + k*(k*5)*(Sample.work 4+1)) (b := findH k h)
    hp.run ?_).weaken le_rfl (max_le hm le_rfl)
  refine (Arrives.bind (v := k*(k*5)*(Sample.work 4+1)) (b := findH k h)
    hf ?_).weaken le_rfl (max_le hm le_rfl)
  rintro j _ ⟨hj,rfl⟩
  refine (he.bind (v := 0) (b := 0) ?_).weaken (by omega) (by unfold findH; omega)
  rintro t _ ⟨_,ht,rfl⟩
  have hb' : actual b t.c = b := by ext i ⟨⟩; rfl
  rw [hb'] at ht
  refine Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨⟨?_,ht⟩,rfl⟩
  intro i
  change b (i,j i) () ≠ 0
  have hj' := hj i rfl
  have hx : probe (Sample.data a C b) () = b := by ext x ⟨⟩; rfl
  rw [hx] at hj'
  rw [hj']
  exact pivot_ne (hs.live _ rfl)

end Rank2.Forest.Inner
