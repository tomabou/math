import FastLDMI.Window.Class.Run

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}

/-!
# Simultaneous class names for both signs

On insertion of a confirmed axis the positive class is used.
For a candidate, the opposite class gives all possible collisions.
-/

abbrev Signed (V : Type) := V ⊕ V
abbrev Keys (V : Type) := Signed V → Option (Signed V)

def forward (p : Keys V) (i : V) := leader p (inl i)
def against (p : Keys V) (i : V) := leader p (inr i)

def ExactKeys (p : Keys V) (q : V → ℤ) :=
  ∀ i j, against p i = forward p j ↔ q i = -q j

def sign (q : V → ℤ) : Signed V → ℤ := Sum.elim q (-q)

def addresses (v : Index V) (q : V → ℤ) : Result (Keys V) :=
  let r := v.add v
  let t := r.value.fill (0:ℤ)
    (fun i => ⟨sign q i,steps [.read,.jump,.read,.read,.read,.add,.write]⟩)
  let b := r.value.fill (none : Option (Signed V)) (fun _ => ⟨none,steps [.write]⟩)
  let d := sort t.value r.value.list
  let h := label t.value b.value d.value
  ⟨h.value,r.cost+t.cost+b.cost+d.cost+h.cost+steps [.read,.read,.jump,.read,
    .read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.write]⟩

def setupT (n : ℕ) := 2000*(n+1)*((n+n).log2+1)

private theorem prep {n z a c w y : ℕ}
    (z₀ : z ≤ 19+19*n+11*n)
    (a₀ : a ≤ 8+(7+7)*(n+n)) (c₀ : c ≤ 8+(7+1)*(n+n))
    (w₀ : w ≤ 19+110*((n+n).log2+1)*(n+n)) (y₀ : y = 4+24*(n+n)) :
    z+a+c+w+y+21 ≤ setupT n := by
  unfold setupT
  nlinarith [Nat.zero_le ((n+n).log2*n)]

omit [Fintype V] in
theorem addresses_ok (v : Index V) (q : V → ℤ) :
    ExactKeys (addresses v q).value q ∧ (addresses v q).cost ≤ setupT v.len := by
  have z := v.add_cost v
  let r := v.add v
  have len : r.value.len = v.len+v.len := by
    letI : Fintype V := Fintype.ofList v.list v.contains
    rw [Index.length,Fintype.card_sum,v.length]
  obtain ⟨p,a⟩ := r.value.fill_spec (n:=7) (0:ℤ)
    (fun i => ⟨sign q i,7⟩) (sign q) (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨b,c⟩ := r.value.fill_spec (n:=1) (none : Option (Signed V))
    (fun _ => ⟨none,1⟩) (fun _ => none) (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨e,w⟩ := sort_ok (sign q) r.value.list
  obtain ⟨u,y⟩ := label_ok (e.1.nodup_iff.mpr r.value.nodup) e.2 (fun _ => none)
  have g (i) := e.1.mem_iff.mpr (r.value.contains i)
  rw [e.1.length_eq] at y
  unfold Index.len at len
  rw [len] at y w
  unfold Index.len
  unfold Index.len at a c z
  rw [len] at a c
  simp only [addresses,steps,List.length_cons,List.length_nil]
  rw [show v.add v = r from rfl,p,b]
  constructor
  · intro i j
    rw [forward,against,u.eq (g _) (g _)]
    change -q i = q j ↔ _
    omega
  change r.cost ≤ 19+19*v.list.length+11*v.list.length at z
  exact prep z a c w y

end
end FastLDMI.Gliding
