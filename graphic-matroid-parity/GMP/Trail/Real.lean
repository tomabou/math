import GMP.Trail.Layer

/-!
# Each returned name is zero or an original coordinate
-/

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

def Original (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (r : ℕ) :=
  r = 0 ∨ ∃ x, num x = r ∧ (config G.matrix s).real x = true

theorem Valid.names (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (walk : Walk h.code i l) : ∀ r ∈ ids l, Original G s r := by
  induction walk with
  | @last i x code =>
    intro r m
    obtain rfl := List.mem_singleton.mp m
    exact .inr ⟨_,rfl,live⟩
  | @step i j x code l t ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl|mem
    · exact .inr ⟨_,rfl,live⟩
    exact ih ((h.codeForest ok.lineage).paired (congrArg Prod.snd code)).1 r mem

theorem Valid.original (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (q : Window) : Original G s (reaches L.2 q (num i)) := by
  obtain ⟨l,w⟩ := ok.real live
  exact (within ok.ready (ok.follows w) q).elim Or.inl (ok.names live w _)

theorem Valid.project_real (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (j f : ℕ) :
    let z := (project (L,num i,j,f)).1
    Original G s z.2.1 ∧ Original G s z.2.2 := by
  rw [project_eq]
  exact ⟨ok.original live _,ok.original live _⟩

end GMP.Trail
