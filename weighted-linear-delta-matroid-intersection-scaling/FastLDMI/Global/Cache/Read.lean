import FastLDMI.Global.Cache.Tariff

/-! # Obtaining the exposed root instance by paid projections -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage Lineup
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}
variable {x₀ x₁ : Memory V W K}
    {q₁ : Device V W}
variable {f : Shift V W K}

def face (q : Device V W) (A : Matrix W W K) :=
  Pulse.fill q.c.v q.c.v fun i j => do
    let y ← Pulse.read q.c.d.real i
    let z ← Pulse.read q.c.d.real j
    Pulse.cell A y z

theorem face_ok (p : Visible univ q₀.c.d.real F₀ X) (B : Matrix V V K) :
    (face q₀ (Tape.table F₀ B)).Ensures (· = Tape.table X.physical B)
      (6+q₀.c.v.len*(8+q₀.c.v.len*19)) :=
  ⟨Matrix.ext fun _ _ => p.visible (mem_univ _) (mem_univ _),
   Pulse.fill_time _ _ (n:=15) (fun _ _ => le_rfl)⟩

def readout (q : Device V W) (h : V) (T : Store V K) (x : Memory V W K) := do
  let y ← Pulse.snd x
  let z ← Pulse.snd y
  let o ← Pulse.fst z
  let a ← Pulse.snd z
  let B ← Pulse.fst a
  let r ← face q B
  let b ← ref T.toBed
  let m ← ref b.m
  let s ← ref b.q
  let u ← Slate.number q.c.v q.c.v.indices m
  let c ← Slate.load q.c.v s h u o
  Pulse.join r c

def price (q : Device V W) := 150*(q.c.v.len+1)^2

theorem readout_ok (s : Scene P T L N H) (x : Correct q₀ P T x₀) (h : V) :
    ∃ X, Badge.Ready P (inside univ) T.toBed L X ∧
      (readout q₀ h T x₀).Ensures (fun z => z.1 = Tape.table X.physical P.mat ∧
        Spoke.Range q₀.c.γ (H+N) univ T.m X z.2) (price q₀) := by
  obtain ⟨S,R,F,b,m,rfl⟩ := x
  obtain ⟨X,i,_,a,r⟩ := Vault.presented s.view s.good.1 s.good.2.1 m.2
    (fun i u => Vault.depth_bound s.view s.tall ⟨i,u,.self _⟩)
  refine ⟨X,a,?_⟩
  have t := face_ok i P.mat
  have k := Slate.load_ok q₀.c.v T.q h r
  have j : q₀.c.v.indices.toFinset = univ :=
    eq_univ_of_forall fun i => List.mem_toFinset.mpr (q₀.c.v.contains i)
  have e := Slate.number_val (m:=T.m) q₀.c.v q₀.c.v.nodup
  rw [j] at e
  unfold readout
  apply Ensures.mono
  · iterate 5 apply after_time (n:=2) le_rfl
    apply Pulse.fixed t.1 t.2
    iterate 3 apply after_time (n:=1) le_rfl
    apply Pulse.fixed e (Slate.number_time ..)
    apply after_time k.2
    exact ⟨⟨rfl,k.1⟩,le_refl 4⟩
  unfold price
  rw [show q₀.c.v.indices.length = q₀.c.v.len from rfl]
  nlinarith only [Nat.zero_le q₀.c.v.len,Nat.zero_le (q₀.c.v.len^2)]

end
end FastLDMI.Global.Cache
