import NR15.Root.BeginOrigin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}



variable {d ℓ : ℕ} (init : Board.Setup M W o rank γ id v)


def burn (v : View F) (i : ℕ) := (decide (kind v i = 2),own v i,true)
def burnt (v : View F) := paintAll (burn v) (fun _ => false) (total v)
def lit (v : View F) (p : Mem Bool) (i : ℕ) :=
  (decide (i < total v) && decide (kind v i = 2)) || p i
def list (v : View F) := markers v (lit v (burnt v))
theorem quick_list : Quick F (fun x : View F => 2*total x) Begin.list := by
  have z : Quick F total (burnt (F:=F)) := quick_paint (by circuit)
    (show Fixed F (fun _ : View F => (fun _ : ℕ => false)) by circuit)
    (f:=burn) (by circuit)
  have t : Quick F (fun x : View F => 2*total x) (fun x => (x,burnt x)) :=
    (Quick.fixed _ Fixed.var).pair (z.enlarge (by intro;omega))
  exact t.seq (quick_markers (r:=fun x : View F × Mem Bool => lit x.1 x.2)
    Fixed.left (by circuit)) (fun _ => rfl)

theorem hit {e : ℕ} (t : paintAll (burn v) (fun _ => false) n e = true) :
    ∃ i < n, kind v i = 2 ∧ own v i = e := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases a : kind v n = 2 ∧ own v n = e
    · exact ⟨n,by omega,a⟩
    have q : paintAll (burn v) (fun _ => false) n e = true := by
      change paintOn (burn v n) _ e = true at t
      rw [paintOn,burn] at t
      by_cases k : kind v n = 2
      · rw [ite_eq_left (decide_eq_true k),store_other _ _
          (Ne.symm (show own v n ≠ e from fun y => a ⟨k,y⟩))] at t
        exact t
      rw [ite_eq_right (by simpa using k)] at t
      exact t
    obtain ⟨i,p,v⟩ := ih q
    exact ⟨i,by omega,v⟩

theorem lit_iff {e : ℕ} : lit v (burnt v) e = true ↔
    ∃ i < total v, kind v i = 2 ∧ (i = e ∨ own v i = e) := by
  simp only [lit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨h,y⟩|u)
    · exact ⟨_,h,y,Or.inl rfl⟩
    obtain ⟨i,p,q,r⟩ := hit u
    exact ⟨_,p,q,Or.inr r⟩
  rintro ⟨i,p,q,rfl|u⟩
  · exact Or.inl ⟨p,q⟩
  exact Or.inr (paint_hit (f:=burn v) (n:=total v) (fun _ _ _ _ => rfl)
    (Or.inr ⟨i,p,decide_eq_true q,u⟩))

include init
theorem listed : Vault.Pointed (slot v id) (stars I rank o) (Begin.list v) := by
  let w := all_stars I rank o
  have a : stars I rank o ⊆ stock rank o o W := (realm_world w).trans world_sub
  apply init.select
  refine ⟨a,?_⟩
  intro x q
  rw [lit_iff]
  constructor
  · rintro ⟨j,u,y,b⟩
    obtain ⟨l,k,rfl⟩ := init.bij.surjOn u
    rw [init.kind l k] at y
    rcases l with l|⟨i,l⟩
    · cases l <;> simp [Port.sort] at y
    let c := Function.update o i l
    have m : tip I c i ∈ stars I rank o :=
      active_tip.mpr ⟨mem_univ _,by simpa [c] using init.first i l k⟩
    have p := w.pair m
    rcases b with t|t
    · have t' : slot v id (tip I c i) = slot v id x := by simpa [slot_tip,c] using t
      exact (init.inj (a m) q t') ▸ m
    have t' : slot v id (pivot I o o i) = slot v id x := by
      rw [init.own (.inr ⟨i,l⟩) k] at t
      simpa [pivot,hub,slot,stem] using t
    exact (init.inj (a p) q t') ▸ p
  intro m
  obtain ⟨i,c,_,t,_,s⟩ := w.form _ m
  have p : present W o (.inr ⟨i,c i⟩) := w.fresh t
  refine ⟨_,init.lt p,init.kind _ p,?_⟩
  rcases s with rfl|rfl
  · exact Or.inr (by rw [init.own _ p];simp [pivot,slot,hub,stem])
  exact Or.inl rfl

end NR15.Root.Board.Begin
