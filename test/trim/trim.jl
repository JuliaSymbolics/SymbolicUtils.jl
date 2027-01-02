using Test, JuliaC

# An executable built with `--trim` only has the methods that a static call compiled.
@testset "hashcons in a trimmed executable" begin
    mktempdir() do dir
        app = joinpath(@__DIR__, "app.jl")
        exe = joinpath(dir, "build", "bin", "app")
        run(
            `$(Base.julia_cmd()) --project=$(Base.active_project()) -m JuliaC --experimental
            --trim=unsafe-warn --project=$(Base.active_project()) --output-exe app
            --bundle $(joinpath(dir, "build")) $app`; wait = true
        )
        @test read(`$exe`, String) == "hashcons ok true\n"
    end
end
