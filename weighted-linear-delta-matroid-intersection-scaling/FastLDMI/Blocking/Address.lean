import FastLDMI.Blocking.Plate

/-! A concrete numbering. The two halves have matching slots and
a final isolated padding address permits empty inputs. -/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} 
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}

namespace Deck

variable {Z : List (Slot V E)} {p : Slot V E} {a₀ b₀ : List V}


abbrev Addr (n : ℕ) := Fin (n+n+1)

def blank (n : ℕ) : Addr n := ⟨n+n,Nat.lt_succ_self _⟩

def addr (n i : ℕ) (b : Bool) : Addr n :=
  if h : i < n then
    if b then ⟨n+i,by omega⟩ else ⟨i,by omega⟩
  else blank n

def flip (n : ℕ) (i : Addr n) : Addr n :=
  if i.val < n then addr n i.val true else addr n (i.val-n) false

def reader (Z : List (Slot V E)) (i : Addr Z.length) : Option (Slot V E × Bool) :=
  if i.val < Z.length then Z[i.val]?.map (·,false)
  else Z[i.val-Z.length]?.map (·,true)

variable {m j h : ℕ} {b : Bool} {u v : Addr Z.length}

theorem addr_left (p : j < m) : (addr m j false).val = j := by simp [addr,p]

theorem addr_right (p : j < m) : (addr m j true).val = m+j := by simp [addr,p]

theorem flip_addr (p : j < m) (b : Bool) : flip m (addr m j b) = addr m j (!b) := by
  cases b <;> simp [flip,addr_left p,addr_right p,p]

theorem flip_blank (m : ℕ) : flip m (blank m) = blank m := by
  simp [flip,blank,addr]

theorem half (m : ℕ) (i : Addr m) : i = blank m ∨ ∃ j < m, ∃ b, i = addr m j b := by
  by_cases a : i.val < m
  · exact .inr ⟨_,a,false,Fin.ext (addr_left a).symm⟩
  by_cases c : i.val = m+m
  · exact .inl (Fin.ext c)
  have h : i.val-m < m := by omega
  exact .inr ⟨_,h,true,Fin.ext (by rw [addr_right h]; omega)⟩

theorem flip_twice (m : ℕ) (i : Addr m) : flip m (flip m i) = i := by
  rcases half m i with rfl|⟨_,a,b,rfl⟩
  · rw [flip_blank,flip_blank]
  rw [flip_addr a,flip_addr a,Bool.not_not]

theorem read_blank (Z : List (Slot V E)) : reader Z (blank Z.length) = none := by
  simp [reader,blank]

theorem read_addr (u : j < Z.length) (b : Bool) :
    reader Z (addr Z.length j b) = Z[j]?.map (·,b) := by
  cases b <;> simp [reader,addr_left u,addr_right u,u]

theorem reader_iff : reader Z u = some (p,b) ↔
    ∃ j, Z[j]? = some p ∧ u = addr Z.length j b := by
  constructor
  · intro w
    rcases half Z.length u with rfl|⟨j,v,b',rfl⟩
    · simp [read_blank] at w
    rw [read_addr v] at w
    obtain ⟨_,a,g⟩ := Option.map_eq_some_iff.mp w
    cases g
    exact ⟨_,a,rfl⟩
  rintro ⟨j,a,rfl⟩
  rw [read_addr (List.getElem?_eq_some_iff.mp a).choose,a]
  rfl

theorem reader_mem (b : Bool) : (∃ i, reader Z i = some (p,b)) ↔ p ∈ Z := by
  simp only [reader_iff,List.mem_iff_getElem?]
  constructor
  · rintro ⟨_,_,a,_⟩; exact ⟨_,a⟩
  rintro ⟨_,a⟩; exact ⟨_,_,a,rfl⟩

theorem reader_flip (a : reader Z u = some (p,b)) :
    reader Z (flip Z.length u) = some (p,!b) := by
  obtain ⟨_,h,rfl⟩ := reader_iff.mp a
  rw [flip_addr (List.getElem?_eq_some_iff.mp h).choose]
  exact reader_iff.mpr ⟨_,h,rfl⟩

theorem reader_inj (d : (Z.filter keys).Nodup) (h : keys p)
    (a : reader Z u = some (p,b)) (w : reader Z v = some (p,b)) : u = v := by
  obtain ⟨_,x,rfl⟩ := reader_iff.mp a
  obtain ⟨_,y,rfl⟩ := reader_iff.mp w
  rw [unique_key d p h x y]

end Deck
end
end FastLDMI.Blocking
