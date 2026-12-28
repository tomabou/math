import GMP.Trail.Setup

/-!
# A paid first-failure query preserving the full library
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

open GMP.Search GMP.Panels.Ancestry

variable {p : Bank} {d : Atlas} {z : Index}

variable {s : Source} {L : Library}

abbrev Ask := Library × ℕ × Window

def seek (x : Ask) : Run (Library × ℕ) :=
  Cost.bind (Cost.frame search (x.1.1,((x.1.2,x.2.2),x.2.1))) fun y =>
  ret ((y.1,y.2.1.1),y.2.2)

theorem seek_checked : Checked Bit seek := by certify_cost [search_checked]

theorem seek_eq (L : Library) (i : ℕ) (q : Window) :
    seek (L,i,q) = ((L,reaches L.2 q i), (search ((L.2,q),i)).2+1) := by
  simp only [seek,Cost.bind,Cost.frame,ret,search_unchanged,Prod.mk.eta,add_zero]

theorem seek_cost :
    ∃ c, ∀ L i q, (seek (L,i,q)).2 ≤ c*(1+L.2.1) := by
  obtain ⟨c,h⟩ := search_price
  refine ⟨c+1,fun L i q => ?_⟩
  have e : (search ((L.2,q),i)).2 ≤ c*(L.2.1+1) := h _
  rw [seek_eq,Nat.add_comm 1 L.2.1,Nat.add_mul,one_mul]
  dsimp only
  omega

def window (L : Library) (J f : ℕ) : Window :=
  let c := cut L.1.2.2 J
  (false,f,c.start,c.stop)

def boundDepth (z : Library × ℕ) := depth (tally z.1.2 (Probe.code z.1.1.1 z.2).1)

def rangeAt (z : Library × ℕ × ℕ) := window z.1 z.2.1 z.2.2

def depth_code : Formula Bit boundDepth := by fixed_formula
def range_code : Formula Bit rangeAt := by fixed_formula

end GMP.Trail
