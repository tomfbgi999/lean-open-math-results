import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators ENNReal

namespace Mo283819

inductive Particle
  | anchor | radius | radiusMoving | count | countMoving
  | down | downLeft | downRight
  | out | back | check | seekCount | countLeft | countRight | afterCount
  | seekRadius | radiusLeft | radiusRight | afterRadius | reload
  deriving DecidableEq

open Particle

instance : Fintype Particle where
  elems := {anchor, radius, radiusMoving, count, countMoving, down, downLeft, downRight,
    out, back, check, seekCount, countLeft, countRight, afterCount, seekRadius, radiusLeft,
    radiusRight, afterRadius, reload}
  complete p := by cases p <;> decide

def velocity : Particle → ℤ
  | .radiusMoving | .countMoving | .downRight | .out | .seekCount | .seekRadius | .reload => 1
  | .downLeft | .back | .check | .afterCount | .afterRadius => -1
  | .countLeft => -3
  | .countRight => 3
  | .radiusLeft => -2
  | .radiusRight => 2
  | _ => 0

abbrev Cell := Finset Particle
abbrev Config := ℤ → Cell

def swaps : List (Cell × Cell) :=
  [({radius,out}, {radius,back}),
   ({count,down,back}, {count,downLeft,check}),
   ({down,back}, {downLeft,check}),
   ({down,back}, {down,out}),
   ({anchor,downLeft,check}, {anchor,down,seekCount}),
   ({count,seekCount}, {countMoving,countLeft}),
   ({anchor,down,countLeft}, {anchor,down,countRight}),
   ({countMoving,radius,countRight}, {count,radius,afterCount}),
   ({countMoving,countRight}, {count,afterCount}),
   ({anchor,down,afterCount}, {anchor,down,seekRadius}),
   ({count,radius,seekRadius}, {count,radiusMoving,radiusLeft}),
   ({radius,seekRadius}, {radiusMoving,radiusLeft}),
   ({anchor,down,radiusLeft}, {anchor,down,radiusRight}),
   ({radiusMoving,radiusRight}, {radius,afterRadius}),
   ({anchor,down,afterRadius}, {anchor,downRight,reload}),
   ({count,downRight,reload}, {count,down,out})]

def swapsPerm : List (Cell × Cell) → Equiv.Perm Cell
  | [] => Equiv.refl _
  | (a,b) :: rest => (Equiv.swap a b).trans (swapsPerm rest)

def collision : Equiv.Perm Cell := swapsPerm swaps

private theorem swap_card (x a b : Cell) (h : a.card = b.card) :
    (Equiv.swap a b x).card = x.card := by
  by_cases ha : x = a
  · subst x
    simpa using h.symm
  by_cases hb : x = b
  · subst x
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem swapsPerm_card (l : List (Cell × Cell))
    (hs : ∀ p ∈ l, p.1.card = p.2.card) (x : Cell) :
    (swapsPerm l x).card = x.card := by
  induction l generalizing x with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨a,b⟩
    change (swapsPerm tail (Equiv.swap a b x)).card = x.card
    rw [ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))]
    exact swap_card x a b (hs (a,b) (by simp))

theorem collision_card (x : Cell) : (collision x).card = x.card := by
  apply swapsPerm_card
  simp only [swaps, List.mem_cons, List.not_mem_nil, or_false]
  intro p hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst p <;> decide

def stream (d : ℤ) (c : Config) (x : ℤ) : Cell :=
  Finset.univ.filter fun p => p ∈ c (x - d * velocity p)

theorem stream_inverse (d : ℤ) (c : Config) :
    stream (-d) (stream d c) = c := by
  funext x
  ext p
  simp [stream]

def update (c : Config) : Config := stream 1 (collision ∘ c)

def reverseUpdate (c : Config) : Config := collision.symm ∘ stream (-1) c

theorem reverse_update (c : Config) : reverseUpdate (update c) = c := by
  simp [update, reverseUpdate, stream_inverse, Function.comp_def]

theorem update_reverse (c : Config) : update (reverseUpdate c) = c := by
  have h := stream_inverse (-1 : ℤ) c
  simp only [neg_neg] at h
  simpa [update, reverseUpdate, Function.comp_def] using h

theorem update_local (c d : Config) (x : ℤ)
    (h : ∀ y ∈ Set.Icc (x-3) (x+3), c y = d y) :
    update c x = update d x := by
  ext p
  have he : x - velocity p ∈ Set.Icc (x-3) (x+3) := by
    cases p <;> simp only [velocity, Set.mem_Icc] <;> omega
  simp [update, stream, h _ he]

def translate (n : ℤ) (c : Config) (x : ℤ) := c (x-n)

theorem update_translate (n : ℤ) (c : Config) :
    update (translate n c) = translate n (update c) := by
  funext x
  ext p
  have h : x - velocity p - n = x - n - velocity p := by omega
  simp [update, stream, translate, h]

noncomputable def weight (c : Config) : ℝ≥0∞ := ∑' x, (c x).card

private noncomputable def indicator (s : Cell) (p : Particle) : ℝ≥0∞ :=
  if p ∈ s then 1 else 0

private theorem weight_eq_tracks (c : Config) :
    weight c = ∑' p, ∑' x, indicator (c x) p := by
  rw [← ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  simp [indicator, tsum_fintype]

private theorem stream_weight (d : ℤ) (c : Config) : weight (stream d c) = weight c := by
  simp only [weight_eq_tracks]
  apply tsum_congr
  intro p
  let shift : ℤ ≃ ℤ :=
    ⟨fun x => x - d * velocity p, fun x => x + d * velocity p,
      by intro x; dsimp; omega, by intro x; dsimp; omega⟩
  simpa [indicator, stream, shift] using shift.tsum_eq (fun x => indicator (c x) p)

theorem update_weight (c : Config) : weight (update c) = weight c := by
  rw [update, stream_weight]
  simp [weight, collision_card]

end Mo283819

#print axioms Mo283819.reverse_update
#print axioms Mo283819.update_reverse
#print axioms Mo283819.update_local
#print axioms Mo283819.update_translate
#print axioms Mo283819.update_weight
