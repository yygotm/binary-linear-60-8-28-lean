import Lake
open Lake DSL

package binaryDistance28 where
  version := v!"0.1.0"
  weakLeanArgs := #["-j1"]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib Binary60
lean_lib Binary58
lean_lib CodeArithmetic
lean_lib BinaryBasics

/-- Build the local import closure in topological order with at most four
outstanding module jobs. All four audit modules are included. -/
@[default_target]
target checked : Unit := do
  let modules : Array Lean.Name := #[
    `BinaryBasics.Basic, `Binary58.IntegerProfiles, `Binary60.CosetCounts,
    `CodeArithmetic.Weight, `Binary58.Statement, `CodeArithmetic.Walsh,
    `CodeArithmetic.Residual, `Binary58.Control, `Binary60.Control,
    `CodeArithmetic.MacWilliams, `CodeArithmetic.Griesmer, `CodeArithmetic.Cubic,
    `CodeArithmetic.Gauss, `CodeArithmetic.Moments, `Binary60.Inputs,
    `CodeArithmetic.Quadratic, `Binary60.BlockMacWilliams, `CodeArithmetic.Formulas,
    `Binary58.Transforms, `Binary60.KT, `CodeArithmetic.ReedMuller,
    `Binary58.Geometry, `CodeArithmetic.Anf, `Binary60.FourBits,
    `Binary60.Control32, `Binary58.Characters, `Binary58.Spectrum,
    `Binary60.Quotient, `Binary60.ThreeBits, `Binary58.Global,
    `Binary58.Preparation, `Binary58.Incidence, `Binary60.Capacities,
    `Binary58.Divisibility, `Binary58.LocalMoments, `Binary58.LineCount,
    `Binary58.Length57, `Binary58.PairData, `Binary60.Moments,
    `Binary58.Main, `Binary60.Local, `Binary60.Reduction,
    `Binary58.Audit, `Binary60.Divisibility, `Binary60.Spectrum,
    `Binary60.D14Reduction, `Binary60.Slices, `Binary60.Distribution,
    `Binary60.W8Degree, `Binary60.D14Spectrum, `Binary60.Auxiliary,
    `Binary60.Planes, `Binary60.AffineSlice, `Binary60.D14Intersections,
    `Binary60.Short, `Binary60.Scalar, `Binary60.D14Packing,
    `Binary60.ShortDistribution, `Binary60.SliceTable, `Binary60.Periods,
    `Binary60.Simplex, `Binary60.Census, `Binary60.W8Input,
    `Binary60.W8Bridge, `Binary60.W8Flat, `Binary60.W8Examples,
    `Binary60.GlobalBounds, `Binary60.W8Five, `Binary60.W8Raw,
    `Binary60.Pencils, `Binary60.W8Layer, `Binary60.SupportBounds,
    `Binary60.Frame, `Binary60.Intersections, `Binary60.W8Rank,
    `Binary60.CubicBounds, `Binary60.Chart, `Binary60.LineBounds,
    `Binary60.PointMoment, `Binary60.W8Sets, `Binary60.Fibers,
    `Binary60.Configurations, `Binary60.W8Span, `Binary60.W8Normal,
    `Binary60.Augment, `Binary60.W8RankOne, `Binary60.Normalize,
    `Binary60.W8Higher, `Binary60.FiberRows, `Binary60.W8Proof,
    `Binary60.ExtraSites, `Binary60.LastModes, `Binary60.ThreeSpectra,
    `Binary60.LastSums, `Binary60.SevenRows, `Binary60.SixRows,
    `Binary60.FourLines, `Binary60.LastArrays, `Binary60.LastBasis,
    `Binary60.Main, `Binary60.D14, `Binary60.Audit,
    `Binary60.Unconditional, `Binary60.AuditD14, `Binary60.AuditW8]
  let mut active := #[]
  for name in modules do
    let some m ← findModule? name | error s!"Unknown module {name}"
    active := active.push (← m.leanArts.fetch)
    if active.size == 4 then
      if let some first := active[0]? then
        discard first.await
        active := active.extract 1 active.size
  for job in active do
    discard job.await
  return Job.nil
