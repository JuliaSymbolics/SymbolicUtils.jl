using Pkg
using SymbolicUtils
using Test

function with_isolated_symbolicutils(f)
    repo_dir = pkgdir(SymbolicUtils)
    prev_project = Base.active_project()
    return mktempdir() do dir
        try
            Pkg.activate(dir; io = devnull)
            Pkg.develop(Pkg.PackageSpec(path = repo_dir); io = devnull)
            f()
        finally
            if prev_project === nothing
                Pkg.activate(; io = devnull)
            else
                Pkg.activate(prev_project; io = devnull)
            end
        end
    end
end

@testset "Combinatorics compat excludes 1.0.3" begin
    comb_uuid = Base.UUID("861a8166-3701-5b0c-9a16-15d98fcdc6aa")
    withenv("JULIA_PKG_PRECOMPILE_AUTO" => "0") do
        for version in (v"1.0.2", v"1.1.0")
            with_isolated_symbolicutils() do
                Pkg.add(
                    Pkg.PackageSpec(
                        name = "Combinatorics", uuid = comb_uuid, version = version
                    );
                    io = devnull,
                )
                @test Pkg.dependencies()[comb_uuid].version == version
            end
        end

        with_isolated_symbolicutils() do
            err = try
                Pkg.add(
                    Pkg.PackageSpec(
                        name = "Combinatorics", uuid = comb_uuid, version = v"1.0.3"
                    );
                    io = devnull,
                )
                nothing
            catch err
                err
            end
            @test err !== nothing
            msg = err === nothing ? "" : sprint(showerror, err)
            @test occursin("Unsatisfiable requirements", msg)
            @test occursin("Combinatorics", msg)
            @test occursin("1.0.3", msg)
        end

        prev_project = Base.active_project()
        err = try
            with_isolated_symbolicutils() do
                throw(ArgumentError("injected failure"))
            end
            nothing
        catch err
            err
        end
        @test err isa ArgumentError && err.msg == "injected failure"
        @test Base.active_project() == prev_project
    end
end
