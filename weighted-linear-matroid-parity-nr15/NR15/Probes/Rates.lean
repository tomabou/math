import NR15.Probes.Count

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}


def flat (M : Model R V A) (j n : ℕ) :=
  maxDelay M.conf * M.scale + j*(128*fixedCost M) + n*(32*M.scale) + (2*n+1)*M.scale

def tariff (M : Model R V A) (j : ℕ) (span cost : Widths) (b : Bool) :=
  delayFee M.conf b * M.scale + (514*(cost b+j*(1+M.scale)) + bonusAt M span b + 3*M.energy b)

def quote (M : Model R V A) (j n : ℕ) (span cost : Widths) (T : Caps) :=
  flat M j n + volume T (tariff M j span cost)

theorem toll (a : Table D G C vecs) (v : Grant D G q T) (j : ℕ) (span cost : Widths) :
    pool M T (reserveAt D j span cost) + allowance D G (Log.none F) ≤
      volume T (fun b => (514*(cost b+j*(1+M.scale)) + bonusAt M span b + 3*M.energy b)) := by
  have h : allowance D G (Log.none F) ≤ pool M T (fun i => 3*M.energy (M.ink i)) := by
    apply sum_le_sum_of_subset
    intro i y
    have m := (mem_sdiff.mp y).1
    exact mem_filter.mpr ⟨mem_range.mpr (a.small _ m),v.paid _ m⟩
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← pool_add]
  refine le_trans (pool_mono ?_) (pool_bound M T _)
  intro i
  dsimp only [reserveAt]
  split <;> omega

theorem estimate (a : Table D G C vecs) (v : Grant D G q T) (j n : ℕ) (span cost : Widths) :
    fund D j span cost T + allowance D G (Log.none F) + n*(32*M.scale) + (2*n+1)*M.scale ≤
      quote M j n span cost T := by
  have h := toll a v j span cost
  let f := fun b => (514*(cost b+j*(1+M.scale)) + bonusAt M span b + 3*M.energy b)
  have e₀ : volume T (tariff M j span cost) =
      volume T (delayFee M.conf) * M.scale + volume T f := by
    unfold volume tariff f
    rw [Nat.add_mul,Nat.mul_add (T false).card,Nat.mul_add (T true).card,
      Nat.mul_assoc (T false).card,Nat.mul_assoc (T true).card]
    omega
  rw [quote,e₀,flat,fund,basic,Nat.add_mul (volume T _)]
  change pool _ _ _ + _ ≤ volume T f at h
  omega

structure Solved (M : Model R V A) (G : Finset ℕ) (C : Columns F)
    (xs : Schedule) (q : Atlas R V A) (r : Reply F) (H : Finset ℕ)
    (T : Caps) (opt : Option Test) : Prop where
  outcome : Outcome M C q r xs opt
  remain : Remain M C H opt
  prev : ∀ i ∈ V, q.key (M.old i) = q.key i
  charge : ∀ rep, Final M q rep → ∀ β, (T β).card +
    2*(activeSet M rep β ∩ H).card ≤ 2*(old M β).card + 2*(extra M G β).card

theorem simulated (w : Stock M marks tips) (v : Original M p)
    (b : Running sys k D (original F marks) p (fund D j span cost₀))
    (a : Table D G C vecs) (t : Trials R G C xs) :
    ∃ (Z : Type) (chan : Channel F Z) (z : Z) (l : List (Msg F)),
      ∃ z₁ r i q H T opt, Works sys k chan z (original F marks) ∧
      List.IsPrefix l (tests D vecs xs) ∧ chan (z,false,original F marks) l (z₁,true,r) i ∧
      depth r ≤ l.length+i ∧
      Solved M G C xs q r H T opt ∧ T = charges D G H q ∧
      (l.length+i)*M.scale ≤ quote M j xs.length span cost₀ T := by
  obtain ⟨p₀,Z,Y,chan,box,y,h,safe,b₀,r,s,f,u,t₀⟩ := begin_top v w b a
  obtain ⟨q,r₀,opt,l,z₁,i,eq,g,y₀,e₀,c⟩ :=
    series b₀ a t r.ok u s (by rw [r.log];exact Known.none _)
  obtain ⟨H,h₁⟩ := g.remain
  have prev (i) (m : i ∈ V) : q.key (M.old i) = q.key i :=
    eq.link (by rw [f,M.heads.fixed _ m])
  let T := charges D G H q
  have grant : Grant D G q T := grant_all D G H prev
  have short : depth r₀ ≤ l.length+i := by
    have a₀ : depth r₀ ≤ 0 + l.length + i := safe _ _ _ _ e₀
    rwa [Nat.zero_add] at a₀
  refine ⟨Z,chan,box.see y,l,z₁,r₀,i,q,H,T,opt,h,y₀,e₀,short,
    ⟨g,h₁,prev,fun _ f₀ β => f₀.count D G H β⟩,rfl,?_⟩
  have h₂ := c T grant (r.safe q T) (trophy_of h₁)
  rw [assetsAt,r.log] at h₂
  have l₀ := y₀.length_le
  rw [len] at l₀
  have l₁ := Nat.mul_le_mul_right M.scale l₀
  have x := t₀ q T
  apply le_trans _ (estimate a grant j xs.length span cost₀)
  rw [Nat.add_mul l.length]
  omega

end Wire
end NR15.WP
