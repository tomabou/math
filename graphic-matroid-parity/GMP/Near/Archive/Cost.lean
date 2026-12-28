import GMP.Near.Archive.Interface

/-!
# Correctness and cost of the single-coordinate builder
-/

namespace GMP.Near.Archive

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Codec GMP.Near.Visit GMP.Near.Route
open GMP.Near.Sample GMP.Reduction.ArrayCode

def budget {k : ℕ} (s : Input k) :=
  s.2.1+s.1.N+s.1.K+s.1.H+s.2.2.size+1+
    (s.1.D+1)*archiveSize s.2.1 s.2.2.size k s.1.G

def factor (A B C b w : ℕ) := A+B+3000*(1+b+w)+273*37+C*(1+w)+20

theorem total {R N K H M D U b w A B C a z r d p : ℕ}
    (ta : a ≤ A*(M+1)) (tz : z ≤ B*(M+1))
    (tr : r ≤ 3000*(R+N+K+H+M*b+M*w+1))
    (td : d ≤ 1+(9+273*(37*(D+1)*U))+1) (tp : p ≤ C*(M*w+1)) :
    (a+z+1)+(r+(d+(p+0+1)+1)+1)+1 ≤
      factor A B C b w * (R+N+K+H+M+1+(D+1)*U) := by
  let L := R+N+K+H+M+1+(D+1)*U
  have costA := ta.trans (Nat.mul_le_mul_left A (show M+1 ≤ L by unfold L; omega))
  have costB := tz.trans (Nat.mul_le_mul_left B (show M+1 ≤ L by unfold L; omega))
  have low : M ≤ L := by unfold L; omega
  have xb := Nat.mul_le_mul_right b low
  have xw := Nat.mul_le_mul_right w low
  have priceR : r ≤ 3000*(1+b+w)*L := by
    rw [Nat.mul_assoc,Nat.mul_comm (1+b+w),Nat.mul_add L,Nat.mul_add L,Nat.mul_one]
    exact tr.trans (Nat.mul_le_mul_left _ (by unfold L at *; omega))
  have priceP : p ≤ C*(1+w)*L := by
    rw [Nat.mul_assoc,Nat.mul_comm (1+w),Nat.mul_add,Nat.mul_one]
    exact tp.trans (Nat.mul_le_mul_left _ (by omega))
  have priceD : d ≤ 11+273*37*L := by
    rw [Nat.mul_assoc 37] at td
    rw [Nat.mul_assoc 273]
    have t : (D+1)*U ≤ L := by unfold L; omega
    omega
  change _ ≤ factor A B C b w * L
  simp only [factor,Nat.add_mul]
  have pos : 1 ≤ L := by unfold L; omega
  omega

variable {k : ℕ} {s : Input k} {l q : Tape} {f : Bool} {d : Virtual.Data}

theorem raw_spec (h : ValidInput s) (t : Tokens s f l) (v : Probes s l q) :
    let y := raw k (s,l,q)
    Virtual.Partition s.1.s l q s.2.1 s.1.N s.1.K s.1.H s.1.G y.1 ∧
    y.2 ≤ 3000*(s.2.1+s.1.N+s.1.K+s.1.H+s.2.2.size*arity k+s.2.2.size*width k+1) := by
  obtain ⟨o,c⟩ := Virtual.setup_spec h.setup.tree t.fit v.fit h.setup.positive
  rw [t.size,v.size] at c
  exact ⟨o,c⟩

theorem jump_spec (h : ValidInput s) (t : Tokens s f l)
    (v : Virtual.Partition s.1.s l q s.2.1 s.1.N s.1.K s.1.H s.1.G d) :
    let y := jump k ((s,l,q),d)
    Jump.Directory s.1.s d.1 d.2.2.1 s.1.D y.1 ∧
    y.2 ≤ 1+(9+273*(37*(s.1.D+1)*archiveSize s.2.1 s.2.2.size k s.1.G))+1 := by
  obtain ⟨o,c⟩ := Jump.setup_spec v.binary.toLinked h.setup.base
  have eq : d.1.size = archiveSize s.2.1 s.2.2.size k s.1.G := by rw [v.size,t.size]; rfl
  simp only [jump,Cost.bind,Cost.size]
  rw [← eq]
  exact ⟨o,Nat.add_le_add_right (Nat.add_le_add_left c _) _⟩

theorem compose (u : Input k → Run Tape) (w : Input k × Tape → Run Tape)
    (y : Job k → Run Virtual.Data) (a p : Kind k → Run (Array ℕ))
    (h : ValidInput s) {A B C : ℕ}
    (ta : Tokens s f (u s).1 ∧ (u s).2 ≤ A*(s.2.2.size+1))
    (tb : ∀ l, Tokens s f l → Probes s l (w (s,l)).1 ∧ (w (s,l)).2 ≤ B*(s.2.2.size+1))
    (tm : ∀ l q, Tokens s f l → Probes s l q →
      Virtual.Partition s.1.s l q s.2.1 s.1.N s.1.K s.1.H s.1.G (y (s,l,q)).1 ∧
      (y (s,l,q)).2 ≤ 3000*(s.2.1+s.1.N+s.1.K+s.1.H+s.2.2.size*arity k+s.2.2.size*width k+1))
    (tj : ∀ l q d, Tokens s f l →
      Virtual.Partition s.1.s l q s.2.1 s.1.N s.1.K s.1.H s.1.G d →
      Jump.Directory s.1.s d.1 d.2.2.1 s.1.D (a ((s,l,q),d)).1 ∧
      (a ((s,l,q),d)).2 ≤ 1+(9+273*(37*(s.1.D+1)*archiveSize s.2.1 s.2.2.size k s.1.G))+1)
    (tp : ∀ z : Kind k, Exact (queryCount k z) (fun i => lookup k (z,i)) (p z).1 ∧
      (p z).2 ≤ C*(queryCount k z+1)) :
    let out := stage (stage u w) (stage y (Fixed.both a p)) s
    Stored s f out.1 ∧ out.2 ≤ factor A B C (arity k) (width k)*budget s := by
  let l := (u s).1
  let q := (w (s,l)).1
  let d := (y (s,l,q)).1
  let z := ((s,l,q),d)
  obtain ⟨v,costV⟩ := tb _ ta.1
  obtain ⟨m,costM⟩ := tm _ _ ta.1 v
  obtain ⟨j,costJ⟩ := tj _ _ _ ta.1 m
  obtain ⟨e,costP⟩ := tp z
  have eq : queryCount k z = s.2.2.size*width k := v.size
  rw [eq] at costP
  simp only [stage,Fixed.both,Cost.bind,ret,keep]
  exact ⟨⟨h,ta.1,v,m,j,e⟩,total ta.2 costV costM costJ costP⟩

theorem build_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ s : Input k, ValidInput s →
      let y := build F f k s
      Stored s f y.1 ∧ y.2 ≤ C*budget s := by
  obtain ⟨A,ta⟩ := tokens_spec F f k
  obtain ⟨B,tb⟩ := probes_spec (f := f) F k
  obtain ⟨C,tc⟩ := table_spec (queryFormula (F := F) k) (lookupFormula k) 0
  refine ⟨factor A B C (arity k) (width k),?_⟩
  intro s h
  exact compose (tokens F f k) (probes F k) (raw k) (jump k) (answers F k)
    h (ta s h) (fun l => tb s l h) (fun _ _ => raw_spec h)
      (fun _ _ _ => jump_spec h) tc

end GMP.Near.Archive
